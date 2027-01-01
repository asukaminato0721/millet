import * as fs from "fs";
import * as os from "os";
import * as path from "path";
import * as vscode from "vscode";
import type { LanguageClient } from "vscode-languageclient/node";
import {
  displayPathForUse,
  ensureTrailingSemicolon,
  formatCmMakeCommand,
  formatUseCommand,
} from "./smlnj-format";
import { parseSmlnjLinks } from "./smlnj-links";

// @sync(smlnj_context)
const SMLNJ_CONTEXT_METHOD = "millet/smlnjContext";

interface SmlnjContextParams {
  textDocument: { uri: string };
  position?: { line: number; character: number };
  text?: string;
}

interface SmlnjContextResult {
  precedingFiles: string[];
  projectFiles: string[];
  source: string | null;
  cmFile: string | null;
}

interface SmlnjTerminalLink extends vscode.TerminalLink {
  uri: vscode.Uri;
  range: vscode.Range;
}

function isSmlnjTerminalLink(
  link: vscode.TerminalLink,
): link is SmlnjTerminalLink {
  return "uri" in link && "range" in link;
}

export class SmlnjManager implements vscode.Disposable {
  private terminal: vscode.Terminal | null = null;
  private terminalCwd: string | undefined = undefined;
  private tempDir: string | null = null;
  private readonly tempToUri = new Map<string, vscode.Uri>();
  private readonly uriToTemp = new Map<string, string>();
  private tempCounter = 0;
  private readonly disposables: vscode.Disposable[] = [];

  constructor(private readonly getClient: () => LanguageClient | null) {
    this.disposables.push(
      vscode.window.onDidCloseTerminal((closed) => {
        if (closed === this.terminal) {
          this.terminal = null;
          this.terminalCwd = undefined;
          this.cleanupTempFiles();
        }
      }),
      vscode.window.registerTerminalLinkProvider({
        provideTerminalLinks: (context) => this.provideTerminalLinks(context),
        handleTerminalLink: (link) => {
          if (isSmlnjTerminalLink(link)) {
            return this.handleTerminalLink(link);
          }
          return undefined;
        },
      }),
      vscode.commands.registerCommand("millet.smlnj.start", () =>
        this.startTerminal(false),
      ),
      vscode.commands.registerCommand("millet.smlnj.restart", () =>
        this.restartTerminal(),
      ),
      vscode.commands.registerCommand("millet.smlnj.sendFile", () =>
        this.sendFile(),
      ),
      vscode.commands.registerCommand("millet.smlnj.sendSelection", () =>
        this.sendSelection(),
      ),
      vscode.commands.registerCommand("millet.smlnj.sendUpToCursor", () =>
        this.sendUpToCursor(),
      ),
      vscode.commands.registerCommand("millet.smlnj.loadProject", () =>
        this.loadProject(),
      ),
    );
  }

  dispose(): void {
    for (const d of this.disposables) {
      d.dispose();
    }
    this.disposables.length = 0;
    this.cleanupTempFiles();
  }

  private resolveCwd(uri?: vscode.Uri): string | undefined {
    if (uri !== undefined) {
      const folder = vscode.workspace.getWorkspaceFolder(uri);
      if (folder !== undefined) {
        return folder.uri.fsPath;
      }
      if (uri.scheme === "file") {
        return path.dirname(uri.fsPath);
      }
    }
    const folders = vscode.workspace.workspaceFolders;
    if (folders !== undefined && folders.length > 0) {
      return folders[0].uri.fsPath;
    }
    return undefined;
  }

  private ensureTerminal(
    uri: vscode.Uri | undefined,
    preserveFocus: boolean,
  ): vscode.Terminal {
    if (this.terminal !== null) {
      this.terminal.show(preserveFocus);
      return this.terminal;
    }
    const config = vscode.workspace.getConfiguration("millet");
    const configuredPath = config.get<string>("smlnj.path");
    const smlCmd =
      typeof configuredPath === "string" && configuredPath.trim().length > 0
        ? configuredPath.trim()
        : "sml";
    const cwd = this.resolveCwd(uri);
    const options: vscode.TerminalOptions =
      process.platform === "win32"
        ? {
            name: "SML/NJ",
            cwd,
            shellPath: "cmd.exe",
            shellArgs: ["/c", smlCmd],
          }
        : {
            name: "SML/NJ",
            cwd,
            shellPath: smlCmd,
          };
    const terminal = vscode.window.createTerminal(options);
    this.terminal = terminal;
    this.terminalCwd = cwd;
    terminal.show(preserveFocus);
    return terminal;
  }

  private startTerminal(preserveFocus: boolean): void {
    const uri = vscode.window.activeTextEditor?.document.uri;
    this.ensureTerminal(uri, preserveFocus);
  }

  private restartTerminal(): void {
    if (this.terminal !== null) {
      const old = this.terminal;
      this.terminal = null;
      this.terminalCwd = undefined;
      this.cleanupTempFiles();
      old.dispose();
    }
    this.startTerminal(false);
  }

  private shouldLoadDependencies(): boolean {
    const config = vscode.workspace.getConfiguration("millet");
    return config.get<boolean>("smlnj.loadDependencies.enable") ?? true;
  }

  private async requestContext(
    document: vscode.TextDocument,
    position?: vscode.Position,
    includeText?: boolean,
  ): Promise<SmlnjContextResult | null> {
    const client = this.getClient();
    if (client === null) {
      return null;
    }
    const params: SmlnjContextParams = {
      textDocument: { uri: document.uri.toString() },
    };
    if (position !== undefined) {
      params.position = { line: position.line, character: position.character };
    }
    if (includeText === true) {
      params.text = document.getText();
    }
    try {
      return await client.sendRequest<SmlnjContextResult>(
        SMLNJ_CONTEXT_METHOD,
        params,
      );
    } catch {
      return null;
    }
  }

  private writeTempFile(uri: vscode.Uri, content: string): string {
    if (this.tempDir === null) {
      this.tempDir = fs.mkdtempSync(path.join(os.tmpdir(), "millet-smlnj-"));
    }
    const key = uri.toString();
    let tempPath = this.uriToTemp.get(key);
    if (tempPath === undefined) {
      const base =
        uri.scheme === "file"
          ? path.basename(uri.fsPath)
          : `${uri.path.replace(/[^A-Za-z0-9._-]/g, "_") || "untitled"}.sml`;
      let candidate = path.join(this.tempDir, base);
      if (this.tempToUri.has(path.resolve(candidate))) {
        this.tempCounter += 1;
        candidate = path.join(this.tempDir, `${this.tempCounter}_${base}`);
      }
      tempPath = candidate;
      this.uriToTemp.set(key, tempPath);
      this.tempToUri.set(path.resolve(tempPath), uri);
    }
    fs.writeFileSync(tempPath, content, "utf8");
    return tempPath;
  }

  private cleanupTempFiles(): void {
    this.tempToUri.clear();
    this.uriToTemp.clear();
    this.tempCounter = 0;
    if (this.tempDir !== null) {
      try {
        fs.rmSync(this.tempDir, { recursive: true, force: true });
      } catch {
        // Ignore cleanup errors on shutdown.
      }
      this.tempDir = null;
    }
  }

  private sendUsePath(terminal: vscode.Terminal, filePath: string): void {
    const resolved = path.resolve(filePath);
    const openDoc = vscode.workspace.textDocuments.find(
      (doc) =>
        doc.uri.scheme === "file" &&
        path.resolve(doc.uri.fsPath) === resolved &&
        doc.isDirty,
    );
    if (openDoc !== undefined) {
      const tempPath = this.writeTempFile(openDoc.uri, openDoc.getText());
      terminal.sendText(formatUseCommand(tempPath), true);
      return;
    }
    const shown = displayPathForUse(filePath, this.terminalCwd);
    terminal.sendText(formatUseCommand(shown), true);
  }

  private sendDocument(
    terminal: vscode.Terminal,
    document: vscode.TextDocument,
  ): void {
    if (document.uri.scheme === "file" && !document.isDirty) {
      const shown = displayPathForUse(document.uri.fsPath, this.terminalCwd);
      terminal.sendText(formatUseCommand(shown), true);
      return;
    }
    const tempPath = this.writeTempFile(document.uri, document.getText());
    terminal.sendText(formatUseCommand(tempPath), true);
  }

  private async sendFile(): Promise<void> {
    const editor = vscode.window.activeTextEditor;
    if (editor === undefined) {
      void vscode.window.showInformationMessage(
        "No active editor to send to SML/NJ.",
      );
      return;
    }
    const { document } = editor;
    const ctx = this.shouldLoadDependencies()
      ? await this.requestContext(document)
      : null;
    const terminal = this.ensureTerminal(document.uri, true);
    if (ctx !== null) {
      for (const depPath of ctx.precedingFiles) {
        this.sendUsePath(terminal, depPath);
      }
    }
    this.sendDocument(terminal, document);
  }

  private sendSelection(): void {
    const editor = vscode.window.activeTextEditor;
    if (editor === undefined) {
      void vscode.window.showInformationMessage(
        "No active editor to send to SML/NJ.",
      );
      return;
    }
    const { document, selection } = editor;
    const raw = selection.isEmpty
      ? document.lineAt(selection.active.line).text
      : document.getText(selection);
    const code = ensureTrailingSemicolon(raw);
    if (code.length === 0) {
      void vscode.window.showInformationMessage(
        "No SML code selected to send to SML/NJ.",
      );
      return;
    }
    const terminal = this.ensureTerminal(document.uri, true);
    terminal.sendText(code, true);
  }

  private async sendUpToCursor(): Promise<void> {
    const editor = vscode.window.activeTextEditor;
    if (editor === undefined) {
      void vscode.window.showInformationMessage(
        "No active editor to send to SML/NJ.",
      );
      return;
    }
    const { document, selection } = editor;
    const pos = selection.active;
    const ctx = await this.requestContext(document, pos, true);
    const loadDeps = this.shouldLoadDependencies();
    const precedingFiles = loadDeps && ctx !== null ? ctx.precedingFiles : [];

    let source: string;
    if (ctx !== null && ctx.source !== null) {
      source = ctx.source;
    } else {
      const lineEnd = document.lineAt(pos.line).range.end;
      source = document.getText(
        new vscode.Range(new vscode.Position(0, 0), lineEnd),
      );
    }

    const hasSource = source.trim().length > 0;
    if (precedingFiles.length === 0 && !hasSource) {
      void vscode.window.showInformationMessage(
        "No SML declarations found before cursor.",
      );
      return;
    }

    const terminal = this.ensureTerminal(document.uri, true);
    for (const depPath of precedingFiles) {
      this.sendUsePath(terminal, depPath);
    }
    if (hasSource) {
      const tempPath = this.writeTempFile(document.uri, source);
      terminal.sendText(formatUseCommand(tempPath), true);
    }
  }

  private async loadProject(): Promise<void> {
    const editor = vscode.window.activeTextEditor;
    const doc = editor?.document;
    if (doc !== undefined && doc.uri.scheme === "file") {
      if (doc.uri.fsPath.toLowerCase().endsWith(".cm")) {
        const terminal = this.ensureTerminal(doc.uri, true);
        const shown = displayPathForUse(doc.uri.fsPath, this.terminalCwd);
        terminal.sendText(formatCmMakeCommand(shown), true);
        return;
      }
      const ctx = await this.requestContext(doc);
      if (ctx !== null) {
        if (ctx.cmFile !== null) {
          const terminal = this.ensureTerminal(doc.uri, true);
          const shown = displayPathForUse(ctx.cmFile, this.terminalCwd);
          terminal.sendText(formatCmMakeCommand(shown), true);
          return;
        }
        if (ctx.projectFiles.length > 0) {
          const terminal = this.ensureTerminal(doc.uri, true);
          for (const filePath of ctx.projectFiles) {
            this.sendUsePath(terminal, filePath);
          }
          return;
        }
      }
    }
    void vscode.window.showInformationMessage(
      "No SML/NJ project (.cm or .mlb) found for the active file.",
    );
  }

  private resolveLinkUri(filePath: string): vscode.Uri | null {
    // 1. Check temp file mapping back to the original editor URI.
    const mapped = this.tempToUri.get(path.resolve(filePath));
    if (mapped !== undefined) {
      return mapped;
    }

    // 2. Absolute path on disk.
    if (path.isAbsolute(filePath)) {
      const resolved = path.resolve(filePath);
      if (fs.existsSync(resolved)) {
        return vscode.Uri.file(resolved);
      }
      return null;
    }

    // 3. Relative to the SML/NJ terminal's working directory.
    if (this.terminalCwd !== undefined) {
      const candidate = path.resolve(this.terminalCwd, filePath);
      if (fs.existsSync(candidate)) {
        return vscode.Uri.file(candidate);
      }
    }

    // 4. Relative to any open workspace folder.
    for (const folder of vscode.workspace.workspaceFolders ?? []) {
      const candidate = path.resolve(folder.uri.fsPath, filePath);
      if (fs.existsSync(candidate)) {
        return vscode.Uri.file(candidate);
      }
    }

    return null;
  }

  private provideTerminalLinks(
    context: vscode.TerminalLinkContext,
  ): SmlnjTerminalLink[] {
    const parsed = parseSmlnjLinks(context.line);
    const links: SmlnjTerminalLink[] = [];
    for (const item of parsed) {
      const uri = this.resolveLinkUri(item.filePath);
      if (uri === null) {
        continue;
      }
      const start = new vscode.Position(item.startLine - 1, item.startCol - 1);
      const end = new vscode.Position(item.endLine - 1, item.endCol - 1);
      const range = start.isAfter(end)
        ? new vscode.Range(start, start)
        : new vscode.Range(start, end);
      const displayName =
        uri.scheme === "file" ? path.basename(uri.fsPath) : uri.toString();
      links.push({
        startIndex: item.startIndex,
        length: item.length,
        tooltip: `Open ${displayName} at line ${item.startLine}, column ${item.startCol}`,
        uri,
        range,
      });
    }
    return links;
  }

  private async handleTerminalLink(link: SmlnjTerminalLink): Promise<void> {
    const doc = await vscode.workspace.openTextDocument(link.uri);
    await vscode.window.showTextDocument(doc, {
      selection: link.range,
      preserveFocus: false,
    });
  }
}
