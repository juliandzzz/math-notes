import type { LeanTacticState, LeanToken } from "./types";

export type LexicalTokenKind =
  | "comment"
  | "docstring"
  | "string"
  | "keyword"
  | "type"
  | "number"
  | "operator";

export interface CodeSegment {
  text: string;
  token: LeanToken | null;
  lexicalKind?: LexicalTokenKind;
}

interface LexicalSpan {
  start: number;
  end: number;
  kind: LexicalTokenKind;
}

const LEAN_KEYWORDS = new Set([
  "def",
  "theorem",
  "lemma",
  "structure",
  "inductive",
  "class",
  "instance",
  "abbrev",
  "opaque",
  "axiom",
  "example",
  "where",
  "by",
  "fun",
  "let",
  "in",
  "have",
  "show",
  "from",
  "suffices",
  "match",
  "with",
  "if",
  "then",
  "else",
  "do",
  "return",
  "for",
  "while",
  "calc",
  "namespace",
  "section",
  "end",
  "open",
  "variable",
  "universe",
  "import",
  "export",
  "noncomputable",
  "private",
  "protected",
  "scoped",
  "local",
  "partial",
  "unsafe",
  "mutual",
  "deriving",
  "extends",
  "set_option",
  "attribute",
  "sorry",
  "admit",
]);

const LEAN_TYPES = new Set(["Type", "Prop", "Sort"]);

const OPERATOR_CHARS = new Set([
  "⟶",
  "⥤",
  "→",
  "←",
  "↔",
  "↦",
  "≫",
  "∘",
  "≅",
  "≃",
  "∀",
  "∃",
  "λ",
  "⊢",
  "≤",
  "≥",
  "≠",
  "∈",
  "∉",
  "⊆",
  "∪",
  "∩",
  "×",
  "⊕",
  "⊗",
  "≈",
  "↾",
]);

function isIdentStart(ch: string): boolean {
  return /[A-Za-z_]/.test(ch);
}

function isIdentBody(ch: string): boolean {
  return /[A-Za-z0-9_'₀-₉ₐ-ₜ]/.test(ch);
}

function isDigit(ch: string): boolean {
  return ch >= "0" && ch <= "9";
}

function scanLeanLexicalLines(lines: string[]): LexicalSpan[][] {
  let blockCommentDepth = 0;
  let blockCommentKind: "comment" | "docstring" = "comment";
  return lines.map((line) => {
    const spans: LexicalSpan[] = [];
    let i = 0;
    const len = line.length;

    while (i < len) {
      if (blockCommentDepth > 0) {
        const start = i;
        while (i < len && blockCommentDepth > 0) {
          if (line[i] === "/" && line[i + 1] === "-") {
            blockCommentDepth += 1;
            i += 2;
          } else if (line[i] === "-" && line[i + 1] === "/") {
            blockCommentDepth -= 1;
            i += 2;
          } else {
            i += 1;
          }
        }
        spans.push({ start, end: i, kind: blockCommentKind });
        continue;
      }

      if (line[i] === "/" && line[i + 1] === "-") {
        const start = i;
        const isDoc = (line[i + 2] === "-" && line[i + 3] !== "/") || line[i + 2] === "!";
        blockCommentKind = isDoc ? "docstring" : "comment";
        blockCommentDepth = 1;
        i += 2;
        while (i < len && blockCommentDepth > 0) {
          if (line[i] === "/" && line[i + 1] === "-") {
            blockCommentDepth += 1;
            i += 2;
          } else if (line[i] === "-" && line[i + 1] === "/") {
            blockCommentDepth -= 1;
            i += 2;
          } else {
            i += 1;
          }
        }
        spans.push({ start, end: i, kind: blockCommentKind });
        continue;
      }

      if (line[i] === "-" && line[i + 1] === "-") {
        spans.push({ start: i, end: len, kind: "comment" });
        break;
      }

      if (line[i] === '"') {
        const start = i;
        i += 1;
        while (i < len) {
          if (line[i] === "\\") {
            i += 2;
          } else if (line[i] === '"') {
            i += 1;
            break;
          } else {
            i += 1;
          }
        }
        spans.push({ start, end: i, kind: "string" });
        continue;
      }

      if (isIdentStart(line[i])) {
        const start = i;
        const prev = start > 0 ? line[start - 1] : "";
        i += 1;
        while (i < len && isIdentBody(line[i])) i += 1;
        if (prev !== "." && !isIdentBody(prev)) {
          const word = line.slice(start, i);
          if (LEAN_TYPES.has(word)) spans.push({ start, end: i, kind: "type" });
          else if (LEAN_KEYWORDS.has(word)) spans.push({ start, end: i, kind: "keyword" });
        }
        continue;
      }

      if (isDigit(line[i])) {
        const start = i;
        const prev = start > 0 ? line[start - 1] : "";
        i += 1;
        while (i < len && isDigit(line[i])) i += 1;
        const next = i < len ? line[i] : "";
        if (prev !== "." && !isIdentBody(prev) && !isIdentBody(next)) {
          spans.push({ start, end: i, kind: "number" });
        }
        continue;
      }

      const two = line.slice(i, i + 2);
      if (line.slice(i, i + 3) === "<->") {
        spans.push({ start: i, end: i + 3, kind: "operator" });
        i += 3;
        continue;
      }
      if (two === ":=" || two === "=>" || two === "->" || two === "<-") {
        spans.push({ start: i, end: i + 2, kind: "operator" });
        i += 2;
        continue;
      }
      if (OPERATOR_CHARS.has(line[i])) {
        spans.push({ start: i, end: i + 1, kind: "operator" });
        i += 1;
        continue;
      }

      i += 1;
    }
    return spans;
  });
}

function pushLexicalPlain(
  segments: CodeSegment[],
  line: string,
  sliceStart: number,
  sliceEnd: number,
  lexicalSpans: LexicalSpan[],
): void {
  if (sliceEnd <= sliceStart) return;
  let cursor = sliceStart;
  for (const span of lexicalSpans) {
    if (span.end <= cursor) continue;
    if (span.start >= sliceEnd) break;
    const start = Math.max(cursor, span.start);
    const end = Math.min(sliceEnd, span.end);
    if (start > cursor) {
      segments.push({ text: line.slice(cursor, start), token: null });
    }
    if (end > start) {
      segments.push({ text: line.slice(start, end), token: null, lexicalKind: span.kind });
      cursor = end;
    }
  }
  if (cursor < sliceEnd) {
    segments.push({ text: line.slice(cursor, sliceEnd), token: null });
  }
}

/**
 * Turns a source file plus absolute token ranges into per-line segments.
 * Token offsets are 1-based lines and 0-based character columns.
 * Uncovered code spans receive Lean 4 lexical highlighting.
 */
export function buildTokenLines(
  source: string,
  tokens: LeanToken[],
  lineOffset = 0,
): CodeSegment[][] {
  const lines = source.split("\n");
  const lexicalPerLine = scanLeanLexicalLines(lines);
  const byLine = new Map<number, LeanToken[]>();
  for (const token of tokens) {
    const localLine = token.line - lineOffset;
    if (localLine < 1 || localLine > lines.length) continue;
    const bucket = byLine.get(localLine);
    if (bucket) bucket.push(token);
    else byLine.set(localLine, [token]);
  }
  return lines.map((line, index) => {
    const lexicalSpans = lexicalPerLine[index] ?? [];
    const lineTokens = (byLine.get(index + 1) ?? []).slice().sort((a, b) => a.col - b.col);
    const segments: CodeSegment[] = [];
    let cursor = 0;
    for (const token of lineTokens) {
      const start = Math.max(0, Math.min(token.col, line.length));
      const end = Math.max(start, Math.min(token.end_col, line.length));
      if (start < cursor) continue;
      if (start > cursor) pushLexicalPlain(segments, line, cursor, start, lexicalSpans);
      if (end > start) {
        segments.push({ text: line.slice(start, end), token });
        cursor = end;
      }
    }
    if (cursor < line.length) pushLexicalPlain(segments, line, cursor, line.length, lexicalSpans);
    if (segments.length === 0) segments.push({ text: "", token: null });
    return segments;
  });
}

/** Lexical-only segmentation for inline Lean snippets in textbook chapters. */
export function buildLeanLexicalLines(source: string): CodeSegment[][] {
  return buildTokenLines(source, [], 0);
}

interface TacticSpan {
  line: number;
  col?: number;
  end_line: number;
  end_col?: number;
  goals_before?: unknown[];
  goals_after?: unknown[];
}

function spanRank(state: TacticSpan, line: number): [number, number, number, number, number] {
  const beforeLen = state.goals_before?.length ?? 0;
  const afterLen = state.goals_after?.length ?? 0;
  const hasAnyGoals = beforeLen > 0 || afterLen > 0 ? 0 : 1;
  const startsOnLine = state.line === line ? 0 : 1;
  const lines = Math.max(0, state.end_line - state.line);
  const columns = Math.max(0, (state.end_col ?? 0) - (state.col ?? 0));
  const hasEvolution = beforeLen > 0 && afterLen > 0 ? 0 : 1;
  return [hasAnyGoals, startsOnLine, lines, columns, hasEvolution];
}

function compareRank(
  a: [number, number, number, number, number],
  b: [number, number, number, number, number],
): number {
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) return a[i] - b[i];
  }
  return 0;
}

/**
 * A line can sit inside several recorded spans: the extractor emits both an
 * enclosing `by` block and the leaf tactics within it, and the outer span often
 * records no goals of its own. The innermost non-empty leaf span is preferred.
 */
export function tacticStateIndexForLine(states: TacticSpan[], line: number): number {
  let best = -1;
  let bestRank: [number, number, number, number, number] | null = null;
  states.forEach((state, index) => {
    if (state.line > line || state.end_line < line) return;
    const rank = spanRank(state, line);
    if (bestRank === null || compareRank(rank, bestRank) < 0) {
      best = index;
      bestRank = rank;
    }
  });
  return best;
}

/** Prefers the first tactic step with live before/after goals over a `by` boundary. */
export function preferredTacticState(states: LeanTacticState[]): LeanTacticState | null {
  if (states.length === 0) return null;
  const ordered = states.slice().sort((a, b) => a.line - b.line || a.col - b.col);
  return (
    ordered.find((state) => state.goals_before.length > 0 && state.goals_after.length > 0) ??
    ordered.find((state) => state.goals_before.length > 0) ??
    ordered[0] ??
    null
  );
}
