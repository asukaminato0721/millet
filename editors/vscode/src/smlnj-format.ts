import * as path from "path";

/** Escapes a string for use inside an SML string literal (`"..."`). */
export function escapeSmlString(s: string): string {
  let out = "";
  for (const ch of s) {
    switch (ch) {
      case "\\":
        out += "\\\\";
        break;
      case '"':
        out += '\\"';
        break;
      case "\n":
        out += "\\n";
        break;
      case "\r":
        out += "\\r";
        break;
      case "\t":
        out += "\\t";
        break;
      default:
        out += ch;
        break;
    }
  }
  return out;
}

/** Formats an SML/NJ `use "...";` command. */
export function formatUseCommand(filePath: string): string {
  return `use "${escapeSmlString(filePath)}";`;
}

/** Formats an SML/NJ `CM.make "...";` command. */
export function formatCmMakeCommand(cmPath: string): string {
  return `CM.make "${escapeSmlString(cmPath)}";`;
}

/**
 * Returns a path relative to `cwd` when `filePath` is strictly inside `cwd`,
 * otherwise returns `filePath` unchanged.
 */
export function displayPathForUse(
  filePath: string,
  cwd: string | undefined,
): string {
  if (cwd === undefined || cwd.length === 0) {
    return filePath;
  }
  const rel = path.relative(cwd, filePath);
  if (
    rel.length > 0 &&
    !rel.startsWith("..") &&
    !path.isAbsolute(rel)
  ) {
    return rel;
  }
  return filePath;
}

/**
 * Returns whether the last non-whitespace, non-comment token in `code` is `;`.
 * Handles SML string literals, char literals, and nested `(* ... *)` block comments.
 */
export function endsWithSemicolon(code: string): boolean {
  let lastNonTrivia = "";
  let i = 0;
  let commentDepth = 0;

  while (i < code.length) {
    if (commentDepth > 0) {
      if (code[i] === "(" && code[i + 1] === "*") {
        commentDepth += 1;
        i += 2;
      } else if (code[i] === "*" && code[i + 1] === ")") {
        commentDepth -= 1;
        i += 2;
      } else {
        i += 1;
      }
      continue;
    }

    // Start of block comment.
    if (code[i] === "(" && code[i + 1] === "*") {
      commentDepth = 1;
      i += 2;
      continue;
    }

    // String literal `"..."`.
    if (code[i] === '"') {
      lastNonTrivia = '"';
      i += 1;
      while (i < code.length) {
        if (code[i] === "\\") {
          i += 2;
        } else if (code[i] === '"') {
          i += 1;
          break;
        } else {
          i += 1;
        }
      }
      continue;
    }

    // Char literal `#"."`.
    if (code[i] === "#" && code[i + 1] === '"') {
      lastNonTrivia = '"';
      i += 2;
      while (i < code.length) {
        if (code[i] === "\\") {
          i += 2;
        } else if (code[i] === '"') {
          i += 1;
          break;
        } else {
          i += 1;
        }
      }
      continue;
    }

    if (!/\s/.test(code[i])) {
      lastNonTrivia = code[i];
    }
    i += 1;
  }

  return lastNonTrivia === ";";
}

/**
 * Trims trailing whitespace and appends a `;` if the SML snippet does not already
 * end with a semicolon token so that SML/NJ evaluates it immediately.
 */
export function ensureTrailingSemicolon(code: string): string {
  const trimmed = code.trimEnd();
  if (trimmed.trim().length === 0) {
    return "";
  }
  return endsWithSemicolon(trimmed) ? trimmed : `${trimmed};`;
}
