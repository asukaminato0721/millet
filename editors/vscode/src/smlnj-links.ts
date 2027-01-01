export interface ParsedSmlnjLink {
  /** 0-based start index in the terminal line. */
  startIndex: number;
  /** Length of the matched link substring in the terminal line. */
  length: number;
  /** Raw file path as reported by SML/NJ. */
  filePath: string;
  /** 1-based start line. */
  startLine: number;
  /** 1-based start column. */
  startCol: number;
  /** 1-based end line. */
  endLine: number;
  /** 1-based end column. */
  endCol: number;
}

const LOCATION_RE = /:(\d+)\.(\d+)(?:-(\d+)\.(\d+))?(?=$|[\s,)\]:;])/g;
const LEADING_PREFIX_RE = /^\s*(?:raised at:\s*)?/;
const EXPLICIT_PATH_START_RE = /^(?:\/|\.\.?[/\\]|[A-Za-z]:[/\\])/;
const LEADING_PUNCT_RE = /^["'([{<]+/;

function extractPathSegment(
  segment: string,
  segmentOffset: number,
  isFirstInLine: boolean,
): { filePath: string; startIndex: number } | null {
  if (segment.length === 0) {
    return null;
  }

  let trimmedStart = 0;
  if (isFirstInLine) {
    const prefixMatch = LEADING_PREFIX_RE.exec(segment);
    if (prefixMatch !== null) {
      trimmedStart = prefixMatch[0].length;
    }
  } else {
    while (trimmedStart < segment.length && /\s/.test(segment[trimmedStart])) {
      trimmedStart += 1;
    }
  }

  const rest = segment.slice(trimmedStart);
  if (rest.length === 0) {
    return null;
  }

  // Strip surrounding opening quotes/brackets if present.
  const punctMatch = LEADING_PUNCT_RE.exec(rest);
  const punctLen = punctMatch !== null ? punctMatch[0].length : 0;
  const candidate = rest.slice(punctLen);

  // If the candidate starts with an explicit root/relative prefix (/, ./, ../, C:\, C:/),
  // allow spaces in the path (e.g. "/Users/bob/My Project/foo.sml").
  if (EXPLICIT_PATH_START_RE.test(candidate)) {
    return {
      filePath: candidate,
      startIndex: segmentOffset + trimmedStart + punctLen,
    };
  }

  // If this is the first location on the line and the candidate contains a path separator
  // without obvious prose prefixes (e.g. "my dir/foo.sml:1.2-1.5 Error: ..."), preserve spaces.
  if (isFirstInLine && /[/\\]/.test(candidate)) {
    return {
      filePath: candidate,
      startIndex: segmentOffset + trimmedStart + punctLen,
    };
  }

  // Otherwise take the last whitespace-delimited token before `:`.
  let lastSpace = -1;
  for (let i = segment.length - 1; i >= trimmedStart; i -= 1) {
    if (/\s/.test(segment[i])) {
      lastSpace = i;
      break;
    }
  }
  const tokenStart = lastSpace === -1 ? trimmedStart : lastSpace + 1;
  const token = segment.slice(tokenStart);
  const tokPunctMatch = LEADING_PUNCT_RE.exec(token);
  const tokPunctLen = tokPunctMatch !== null ? tokPunctMatch[0].length : 0;
  const filePath = token.slice(tokPunctLen);
  if (filePath.length === 0) {
    return null;
  }
  return {
    filePath,
    startIndex: segmentOffset + tokenStart + tokPunctLen,
  };
}

/**
 * Parses SML/NJ error, warning, and exception backtrace locations from a terminal line.
 *
 * SML/NJ reports locations in the form:
 * - `file.sml:10.5`
 * - `file.sml:10.5-10.12`
 * - `file.sml:10.5-12.3`
 * - `  raised at: file.sml:10.5-10.12`
 */
export function parseSmlnjLinks(line: string): ParsedSmlnjLink[] {
  const results: ParsedSmlnjLink[] = [];
  LOCATION_RE.lastIndex = 0;
  let prevEnd = 0;
  let match: RegExpExecArray | null;

  while ((match = LOCATION_RE.exec(line)) !== null) {
    const colonIdx = match.index;
    const matchEnd = colonIdx + match[0].length;
    const startLine = Number.parseInt(match[1], 10);
    const startCol = Number.parseInt(match[2], 10);
    const endLine =
      match[3] !== undefined ? Number.parseInt(match[3], 10) : startLine;
    const endCol =
      match[4] !== undefined ? Number.parseInt(match[4], 10) : startCol;

    const segment = line.slice(prevEnd, colonIdx);
    const extracted = extractPathSegment(segment, prevEnd, prevEnd === 0);
    prevEnd = matchEnd;

    if (extracted === null) {
      continue;
    }
    if (
      extracted.filePath === "stdIn" ||
      startLine < 1 ||
      startCol < 1 ||
      endLine < 1 ||
      endCol < 1
    ) {
      continue;
    }

    results.push({
      startIndex: extracted.startIndex,
      length: matchEnd - extracted.startIndex,
      filePath: extracted.filePath,
      startLine,
      startCol,
      endLine,
      endCol,
    });
  }

  return results;
}
