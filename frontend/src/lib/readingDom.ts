import { referenceLabel } from "../components/Hovercard";
import { buildLeanLexicalLines } from "./mathml";
import type { LeanRefBadge, PagePayload } from "./types";
import { parseInlineTitleParts } from "./utils";

const ENV_KIND_LABELS: Record<string, string> = {
  definition: "Definition",
  theorem: "Theorem",
  proposition: "Proposition",
  lemma: "Lemma",
  corollary: "Corollary",
  example: "Example",
  exercise: "Exercise",
  remark: "Remark",
  "key-idea": "Key Idea",
  "reference-note": "Reference Note",
  prerequisites: "Prerequisites",
  recall: "Recall",
};

function envKindLabel(kind: string | undefined): string {
  if (!kind) return "";
  const known = ENV_KIND_LABELS[kind];
  if (known) return known;
  const words = kind.replaceAll("-", " ");
  return words.charAt(0).toUpperCase() + words.slice(1);
}

function appendFormattedTitle(parent: HTMLElement, raw: string): void {
  for (const part of parseInlineTitleParts(raw)) {
    if (part.kind === "code") {
      const code = document.createElement("code");
      code.className = "env-title-code";
      code.textContent = part.value;
      parent.append(code);
    } else {
      parent.append(document.createTextNode(part.value));
    }
  }
}

/** Typst puts theorem/definition metadata in data attributes, so the reader synthesizes it. */
function buildEnvTitle(section: HTMLElement): HTMLDivElement {
  const kind = envKindLabel(section.dataset.kind);
  const number = section.dataset.number?.trim() ?? "";
  const caption = section.dataset.title?.trim() ?? "";
  const title = document.createElement("div");
  title.className = "env-title";

  if (kind || number) {
    const label = document.createElement("span");
    label.className = "env-label";
    if (kind) {
      const kindEl = document.createElement("span");
      kindEl.className = "env-kind";
      kindEl.textContent = kind;
      label.append(kindEl);
    }
    if (number) {
      if (kind) label.append(" ");
      const numberEl = document.createElement("span");
      numberEl.className = "env-number";
      numberEl.textContent = number;
      label.append(numberEl);
    }
    title.append(label);
  }

  if (caption) {
    if (kind || number) {
      const sep = document.createElement("span");
      sep.className = "env-sep";
      sep.setAttribute("aria-hidden", "true");
      sep.textContent = " · ";
      title.append(sep);
    }
    const subtitle = document.createElement("span");
    subtitle.className = "env-subtitle";
    appendFormattedTitle(subtitle, caption);
    title.append(subtitle);
  }

  if (section.id) {
    const label = [kind, number].filter(Boolean).join(" ") || section.id;
    const anchor = document.createElement("a");
    anchor.className = "env-anchor";
    anchor.href = `#${section.id}`;
    anchor.textContent = "#";
    anchor.title = "Copy permalink";
    anchor.setAttribute("aria-label", `Permalink to ${caption ? `${label}: ${caption}` : label}`);
    title.append(anchor);
  }
  return title;
}

function buildEnvToolbar(label: string, refs: LeanRefBadge[]): HTMLDivElement {
  const toolbar = document.createElement("div");
  toolbar.className = "env-toolbar";
  const button = createLeanSourceAction();
  button.dataset.leanLabel = label;
  button.title = refs.map((ref) => ref.decl).join(", ");
  button.setAttribute("aria-label", "Lean source for this result");
  toolbar.append(button);
  return toolbar;
}

function createLeanSourceAction(): HTMLButtonElement {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "lean-source-action";
  const glyph = document.createElement("span");
  glyph.className = "lean-source-action-glyph";
  glyph.setAttribute("aria-hidden", "true");
  glyph.textContent = "{}";
  button.append(glyph, document.createTextNode("Lean source"));
  return button;
}

function createRegionAction(path: string, region: string): HTMLButtonElement {
  const button = createLeanSourceAction();
  button.classList.add("lean-snippet-action");
  button.dataset.leanPath = path;
  button.dataset.leanRegion = region;
  button.setAttribute("aria-label", `Lean source for ${region}`);
  return button;
}

function highlightSnippetCode(codeEl: HTMLElement): void {
  if (codeEl.dataset.highlighted === "true") return;
  const raw = codeEl.textContent ?? "";
  if (!raw) return;
  const lines = buildLeanLexicalLines(raw);
  const frag = document.createDocumentFragment();
  lines.forEach((segments, lineIndex) => {
    if (lineIndex > 0) frag.append(document.createTextNode("\n"));
    for (const seg of segments) {
      if (seg.lexicalKind) {
        const span = document.createElement("span");
        span.className = `tok-${seg.lexicalKind}`;
        span.textContent = seg.text;
        frag.append(span);
      } else {
        frag.append(document.createTextNode(seg.text));
      }
    }
  });
  codeEl.replaceChildren(frag);
  codeEl.dataset.highlighted = "true";
}

export function decorateReadingContainer(container: HTMLElement, page: PagePayload): void {
  for (const anchor of container.querySelectorAll<HTMLAnchorElement>("a[href]")) {
    const href = anchor.getAttribute("href") ?? "";
    if (/^https?:/i.test(href) && !href.startsWith(window.location.origin)) {
      anchor.target = "_blank";
      anchor.rel = "noreferrer noopener";
    }
    if (referenceLabel(anchor)) anchor.setAttribute("aria-expanded", "false");
  }

  for (const image of container.querySelectorAll<HTMLImageElement>("img")) {
    image.loading = "lazy";
    image.decoding = "async";
  }

  for (const table of container.querySelectorAll<HTMLTableElement>("table")) {
    if (table.closest(".reading-table-wrap") || table.closest("math")) continue;
    const wrap = document.createElement("div");
    wrap.className = "reading-table-wrap";
    wrap.tabIndex = 0;
    wrap.setAttribute("role", "region");
    wrap.setAttribute("aria-label", "Table");
    table.parentNode?.insertBefore(wrap, table);
    wrap.append(table);
  }

  for (const section of container.querySelectorAll<HTMLElement>("section.env")) {
    if (section.querySelector(":scope > .env-head")) continue;
    const existingTitle = section.querySelector<HTMLElement>(":scope > .env-title");
    let toolbar = section.querySelector<HTMLElement>(":scope > .env-toolbar");
    const refs = section.id ? page.lean_labels[section.id] : undefined;
    if (refs && refs.length > 0 && !toolbar) {
      toolbar = buildEnvToolbar(section.id, refs);
    }
    const title = existingTitle ?? buildEnvTitle(section);
    if (toolbar) toolbar.remove();
    const head = document.createElement("div");
    head.className = "env-head";
    head.append(title);
    if (toolbar) head.append(toolbar);
    section.prepend(head);
  }

  for (const proof of container.querySelectorAll<HTMLElement>(".env-proof")) {
    if (proof.querySelector(":scope > .env-title")) continue;
    const title = document.createElement("div");
    title.className = "env-title";
    title.textContent = `${proof.dataset.title?.trim() || "Proof"}.`;
    proof.prepend(title);
  }

  for (const snippet of container.querySelectorAll<HTMLElement>(".lean-snippet")) {
    const prev = snippet.previousElementSibling;
    if (prev?.classList.contains("lean-source-caption")) {
      prev.remove();
    }
    const codeEl = snippet.querySelector<HTMLElement>("pre > code");
    if (codeEl) highlightSnippetCode(codeEl);
    if (snippet.querySelector(":scope > .lean-snippet-header")) continue;
    const path = snippet.dataset.leanPath;
    const region = snippet.dataset.leanRegion;
    if (!path || !region) continue;

    const header = document.createElement("div");
    header.className = "lean-snippet-header";
    const meta = document.createElement("span");
    meta.className = "lean-snippet-meta";
    meta.title = `${path}#${region}`;
    meta.append(path.slice(path.lastIndexOf("/") + 1), document.createElement("wbr"), `#${region}`);

    header.append(meta, createRegionAction(path, region));
    snippet.prepend(header);
  }

  for (const caption of container.querySelectorAll<HTMLElement>(".lean-source-caption")) {
    const path = caption.dataset.leanPath;
    const region = caption.dataset.leanRegion;
    if (!path || !region) continue;
    if (caption.querySelector(".lean-snippet-action")) continue;
    const next = caption.nextElementSibling;
    if (next && next.tagName === "DIV" && next.children.length === 0 && !next.textContent?.trim()) {
      next.remove();
    }
    caption.classList.add("lean-caption-bar");
    caption.append(createRegionAction(path, region));
  }
}

/**
 * Synchronizes horizontal-scroll state for equations within a visible subtree:
 * promotes only overflowing display equations into scroll containers, and wraps
 * inline formulas wider than their containing block. Running per visible block
 * avoids forcing layout on off-screen `content-visibility: auto` subtrees.
 */
export function syncMathLayoutInScope(scope: HTMLElement): void {
  const blockWraps: HTMLElement[] = [];
  if (scope.classList.contains("reading-math-wrap")) blockWraps.push(scope);
  else blockWraps.push(...scope.querySelectorAll<HTMLElement>(".reading-math-wrap"));

  const inlineMaths = scope.querySelectorAll<HTMLElement>(
    'mjx-container[jax="CHTML"]:not([display="true"])',
  );
  if (blockWraps.length === 0 && inlineMaths.length === 0) return;

  // Pass 1: read only.
  const blockStates: { wrap: HTMLElement; overflowing: boolean }[] = [];
  for (const wrap of blockWraps) {
    const inner = wrap.firstElementChild as HTMLElement | null;
    if (!inner) continue;
    const available = wrap.clientWidth;
    if (available <= 0) continue;
    const overflowing = inner.getBoundingClientRect().width > available + 1;
    blockStates.push({ wrap, overflowing });
  }

  const wraps: { math: HTMLElement; existing: HTMLElement | null }[] = [];
  const unwraps: { math: HTMLElement; existing: HTMLElement }[] = [];
  const availableByBlock = new Map<Element, number>();

  for (const math of inlineMaths) {
    if (math.closest("table, .reading-math-wrap")) continue;
    const existing = math.parentElement?.classList.contains("reading-inline-math-wrap")
      ? math.parentElement
      : null;
    const block = (existing ?? math).parentElement?.closest<HTMLElement>(
      "p, li, dd, blockquote, figcaption, section.env, .reading-surface",
    );
    if (!block) continue;
    let available = availableByBlock.get(block);
    if (available === undefined) {
      const style = getComputedStyle(block);
      available =
        block.clientWidth -
        (Number.parseFloat(style.paddingLeft) || 0) -
        (Number.parseFloat(style.paddingRight) || 0);
      availableByBlock.set(block, available);
    }
    if (available <= 0) continue;
    const width = math.getBoundingClientRect().width;
    if (!existing && width > available + 1) wraps.push({ math, existing: null });
    else if (existing && width <= available - 2) unwraps.push({ math, existing });
  }

  // Pass 2: write only.
  for (const { wrap, overflowing } of blockStates) {
    wrap.classList.toggle("is-overflowing", overflowing);
    if (overflowing) wrap.tabIndex = 0;
    else wrap.removeAttribute("tabindex");
  }
  for (const { math } of wraps) {
    const wrap = document.createElement("span");
    wrap.className = "reading-inline-math-wrap";
    wrap.tabIndex = 0;
    wrap.setAttribute("role", "region");
    wrap.setAttribute("aria-label", "Inline formula");
    math.parentNode?.insertBefore(wrap, math);
    wrap.append(math);
  }
  for (const { math, existing } of unwraps) {
    existing.parentNode?.insertBefore(math, existing);
    existing.remove();
  }
}
