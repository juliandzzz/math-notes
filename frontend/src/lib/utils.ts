export function cn(...values: Array<string | false | null | undefined>): string {
  return values.filter(Boolean).join(" ");
}

const numberFormat = new Intl.NumberFormat("en-US");

export function formatCount(value: number): string {
  return numberFormat.format(value);
}

export function clamp(value: number, min: number, max: number): number {
  return Math.min(max, Math.max(min, value));
}

export function safeDecode(value: string): string {
  try {
    return decodeURIComponent(value);
  } catch {
    return value;
  }
}

export function percent(part: number, total: number): number {
  if (total <= 0) return 0;
  return Math.round((part / total) * 100);
}

export function kindLabel(kind: string): string {
  if (!kind) return "Result";
  return kind
    .split(/[-_]/)
    .map((word) => word.charAt(0).toUpperCase() + word.slice(1))
    .join(" ");
}

export function chapterLabel(chapterNum: number | null): string {
  return chapterNum === null ? "" : `Chapter ${chapterNum}`;
}

export function initials(value: string): string {
  return value
    .split(/\s+/)
    .filter(Boolean)
    .slice(0, 2)
    .map((word) => word[0]?.toUpperCase() ?? "")
    .join("");
}
export interface InlineTitlePart {
  kind: "text" | "code";
  value: string;
}

const GREEK_INLINE: Record<string, string> = {
  omega: "ω",
  alpha: "α",
  beta: "β",
  gamma: "γ",
  delta: "δ",
  epsilon: "ε",
  varepsilon: "ε",
  lambda: "λ",
  mu: "μ",
  pi: "π",
  rho: "ρ",
  sigma: "σ",
  tau: "τ",
  phi: "φ",
  psi: "ψ",
  theta: "θ",
};

function normalizeInlineMath(value: string): string {
  return value.replace(/\$([^$]+)\$/g, (_full, inner: string) => {
    const cleaned = inner.trim().replace(/^\\/, "");
    return GREEK_INLINE[cleaned] ?? cleaned;
  });
}

/** Split inline code ticks and simple `$math$` tokens for safe title rendering. */
export function parseInlineTitleParts(raw: string): InlineTitlePart[] {
  const normalized = normalizeInlineMath(raw);
  const parts: InlineTitlePart[] = [];
  const pattern = /`([^`]+)`/g;
  let last = 0;
  for (const match of normalized.matchAll(pattern)) {
    const idx = match.index ?? 0;
    if (idx > last) parts.push({ kind: "text", value: normalized.slice(last, idx) });
    parts.push({ kind: "code", value: match[1] });
    last = idx + match[0].length;
  }
  if (last < normalized.length) parts.push({ kind: "text", value: normalized.slice(last) });
  if (parts.length === 0) parts.push({ kind: "text", value: normalized });
  return parts;
}
