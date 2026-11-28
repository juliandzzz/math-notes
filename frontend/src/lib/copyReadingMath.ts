import type { ClipboardEvent } from "react";

const MATH_SELECTOR = 'mjx-container[jax="CHTML"]';

export function copyReadingMath(event: ClipboardEvent<HTMLElement>) {
  const article = event.currentTarget;
  const document = article.ownerDocument;
  const selection = document.getSelection();
  if (!selection || selection.isCollapsed || selection.rangeCount !== 1) return;

  const range = selection.getRangeAt(0);
  if (!article.contains(range.startContainer) || !article.contains(range.endContainer)) return;

  const fragment = cloneSelection(range);
  const formulas = fragment.querySelectorAll(MATH_SELECTOR);
  if (formulas.length === 0) return;

  const content = document.createElement("div");
  content.append(fragment);
  const html = content.innerHTML;
  // Replace MathJax CHTML containers with build-time plain math text for clean clipboard copy.
  for (const formula of formulas) {
    const text = document.createElement(
      formula.getAttribute("display") === "true" ? "div" : "span",
    );
    text.style.whiteSpace = "pre-wrap";
    text.textContent = formula.getAttribute("data-math-text") ?? formula.textContent ?? "";
    formula.replaceWith(text);
  }

  const plain = renderedText(content);
  event.clipboardData.setData("text/plain", plain);
  event.clipboardData.setData("text/html", html);
  event.preventDefault();
}

function cloneSelection(range: Range): DocumentFragment {
  const fragment = range.cloneContents();
  const ancestor = range.commonAncestorContainer;
  const element = ancestor instanceof Element ? ancestor : ancestor.parentElement;
  const math = element?.closest(MATH_SELECTOR);
  if (!math) return fragment;

  // A selection wholly inside a formula clones only inner <mjx-*> nodes without <mjx-container>.
  const wrapper = math.cloneNode(false) as Element;
  wrapper.append(fragment);
  fragment.append(wrapper);
  return fragment;
}

function renderedText(content: HTMLElement): string {
  const document = content.ownerDocument;
  const host = document.createElement("div");
  host.inert = true;
  host.style.cssText = "position:fixed;inset:0 0 auto;height:0;overflow:hidden;opacity:0";
  // Let the browser keep HTML paragraph and line boundaries without exposing cloned IDs.
  host.attachShadow({ mode: "closed" }).append(content);
  document.body.append(host);
  try {
    // biome-ignore lint/performance/useDomNodeTextContent: Preserve HTML paragraph and line breaks.
    return content.innerText;
  } finally {
    host.remove();
  }
}
