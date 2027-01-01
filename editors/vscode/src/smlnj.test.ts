import * as assert from "node:assert/strict";
import { describe, it } from "node:test";
import {
  displayPathForUse,
  endsWithSemicolon,
  ensureTrailingSemicolon,
  escapeSmlString,
  formatCmMakeCommand,
  formatUseCommand,
} from "./smlnj-format";
import { parseSmlnjLinks } from "./smlnj-links";

describe("parseSmlnjLinks", () => {
  it("parses single-line range errors", () => {
    const line = "foo.sml:10.5-10.12 Error: unbound variable or constructor: bar";
    const links = parseSmlnjLinks(line);
    assert.deepEqual(links, [
      {
        startIndex: 0,
        length: "foo.sml:10.5-10.12".length,
        filePath: "foo.sml",
        startLine: 10,
        startCol: 5,
        endLine: 10,
        endCol: 12,
      },
    ]);
    assert.equal(
      line.slice(links[0].startIndex, links[0].startIndex + links[0].length),
      "foo.sml:10.5-10.12",
    );
  });

  it("parses multi-line range warnings", () => {
    const line = "src/foo.sml:10.5-12.3 Warning: match nonexhaustive";
    const links = parseSmlnjLinks(line);
    assert.deepEqual(links, [
      {
        startIndex: 0,
        length: "src/foo.sml:10.5-12.3".length,
        filePath: "src/foo.sml",
        startLine: 10,
        startCol: 5,
        endLine: 12,
        endCol: 3,
      },
    ]);
  });

  it("parses point locations without end range", () => {
    const line = "foo.sml:10.5 Error: syntax error found at EOF";
    const links = parseSmlnjLinks(line);
    assert.deepEqual(links, [
      {
        startIndex: 0,
        length: "foo.sml:10.5".length,
        filePath: "foo.sml",
        startLine: 10,
        startCol: 5,
        endLine: 10,
        endCol: 5,
      },
    ]);
  });

  it("parses exception backtrace lines with raised at prefix and indentation", () => {
    const line1 = "  raised at: Basis/Implementation/vector.sml:43.47-43.56";
    const links1 = parseSmlnjLinks(line1);
    assert.equal(links1.length, 1);
    assert.equal(links1[0].filePath, "Basis/Implementation/vector.sml");
    assert.equal(links1[0].startLine, 43);
    assert.equal(links1[0].startCol, 47);
    assert.equal(links1[0].endLine, 43);
    assert.equal(links1[0].endCol, 56);
    assert.equal(
      line1.slice(links1[0].startIndex, links1[0].startIndex + links1[0].length),
      "Basis/Implementation/vector.sml:43.47-43.56",
    );

    const line2 = "             foo.sml:15.10-15.20";
    const links2 = parseSmlnjLinks(line2);
    assert.equal(links2.length, 1);
    assert.equal(links2[0].filePath, "foo.sml");
    assert.equal(
      line2.slice(links2[0].startIndex, links2[0].startIndex + links2[0].length),
      "foo.sml:15.10-15.20",
    );
  });

  it("parses Unix and Windows paths containing spaces", () => {
    const unixLine = "/home/bob/My Project/foo.sml:3.1-3.10 Error: type mismatch";
    const unixLinks = parseSmlnjLinks(unixLine);
    assert.equal(unixLinks.length, 1);
    assert.equal(unixLinks[0].filePath, "/home/bob/My Project/foo.sml");
    assert.equal(
      unixLine.slice(
        unixLinks[0].startIndex,
        unixLinks[0].startIndex + unixLinks[0].length,
      ),
      "/home/bob/My Project/foo.sml:3.1-3.10",
    );

    const winLine = "C:\\Users\\bob\\My Project\\foo.sml:3.1-3.10 Error: bad";
    const winLinks = parseSmlnjLinks(winLine);
    assert.equal(winLinks.length, 1);
    assert.equal(winLinks[0].filePath, "C:\\Users\\bob\\My Project\\foo.sml");
    assert.equal(
      winLine.slice(
        winLinks[0].startIndex,
        winLinks[0].startIndex + winLinks[0].length,
      ),
      "C:\\Users\\bob\\My Project\\foo.sml:3.1-3.10",
    );
  });

  it("skips stdIn locations and non-location lines", () => {
    assert.deepEqual(
      parseSmlnjLinks("stdIn:1.1-1.5 Error: unbound variable or constructor: x"),
      [],
    );
    assert.deepEqual(parseSmlnjLinks("[opening foo.sml]"), []);
    assert.deepEqual(parseSmlnjLinks("val x = 1 : int"), []);
  });

  it("parses multiple locations on the same line", () => {
    const line = "foo.sml:1.2-1.5 and bar.sml:3.4-3.8";
    const links = parseSmlnjLinks(line);
    assert.equal(links.length, 2);
    assert.equal(links[0].filePath, "foo.sml");
    assert.equal(links[1].filePath, "bar.sml");
    assert.equal(
      line.slice(links[1].startIndex, links[1].startIndex + links[1].length),
      "bar.sml:3.4-3.8",
    );
  });
});

describe("smlnj-format", () => {
  it("escapes SML string literals", () => {
    assert.equal(escapeSmlString('C:\\a\\b "c"'), 'C:\\\\a\\\\b \\"c\\"');
    assert.equal(formatUseCommand("a/b.sml"), 'use "a/b.sml";');
    assert.equal(formatCmMakeCommand("sources.cm"), 'CM.make "sources.cm";');
  });

  it("computes relative paths when strictly inside cwd", () => {
    assert.equal(
      displayPathForUse("/proj/src/a.sml", "/proj"),
      "src/a.sml",
    );
    assert.equal(
      displayPathForUse("/other/a.sml", "/proj"),
      "/other/a.sml",
    );
    assert.equal(displayPathForUse("/proj/a.sml", undefined), "/proj/a.sml");
  });

  it("detects trailing semicolons across comments and strings", () => {
    assert.equal(endsWithSemicolon("val x = 1;"), true);
    assert.equal(endsWithSemicolon("val x = 1; (* comment *)"), true);
    assert.equal(endsWithSemicolon("val x = 1 (* (* nested *) *)"), false);
    assert.equal(endsWithSemicolon('val s = ";"'), false);
    assert.equal(endsWithSemicolon('val c = #";"'), false);
    assert.equal(endsWithSemicolon('val s = "(*"; val x = 1;'), true);

    assert.equal(ensureTrailingSemicolon("  \n  "), "");
    assert.equal(ensureTrailingSemicolon("1 + 2  \n"), "1 + 2;");
    assert.equal(ensureTrailingSemicolon("1 + 2;  \n"), "1 + 2;");
    assert.equal(
      ensureTrailingSemicolon("val x = 1 (* hi *)"),
      "val x = 1 (* hi *);",
    );
    assert.equal(
      ensureTrailingSemicolon("val x = 1; (* hi *)"),
      "val x = 1; (* hi *)",
    );
  });
});
