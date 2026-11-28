const ALLOWED_SNIPPET_TAGS = new Set(["MARK", "EM", "STRONG", "B", "I", "CODE", "BR"]);
const DROP_PREVIEW_TAGS = new Set([
  "SCRIPT",
  "STYLE",
  "IFRAME",
  "OBJECT",
  "EMBED",
  "LINK",
  "META",
  "BASE",
]);

export function escapeHtml(value: string): string {
  return value
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

function escapeRegExp(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

export function highlightText(value: string, query: string): string {
  const escaped = escapeHtml(value);
  const terms = query
    .trim()
    .split(/\s+/)
    .filter((term) => term.length > 1)
    .slice(0, 8)
    .map(escapeRegExp);
  if (terms.length === 0) return escaped;
  const pattern = new RegExp(`(${terms.join("|")})`, "gi");
  return escaped.replace(pattern, "<mark>$1</mark>");
}

/** Search snippets come from the server as either plain text or <mark> HTML. */
export function sanitizeSnippet(snippet: string, query: string): string {
  if (!/<\/?[a-z][^>]*>/i.test(snippet)) return highlightText(snippet, query);
  const document_ = new DOMParser().parseFromString(snippet, "text/html");
  const walk = (node: Node, output: string[]): void => {
    for (const child of Array.from(node.childNodes)) {
      if (child.nodeType === Node.TEXT_NODE) {
        output.push(escapeHtml(child.textContent ?? ""));
      } else if (child.nodeType === Node.ELEMENT_NODE) {
        const element = child as Element;
        if (!ALLOWED_SNIPPET_TAGS.has(element.tagName)) {
          walk(element, output);
          continue;
        }
        const tag = element.tagName.toLowerCase();
        if (tag === "br") {
          output.push(" ");
          continue;
        }
        output.push(`<${tag}>`);
        walk(element, output);
        output.push(`</${tag}>`);
      }
    }
  };
  const output: string[] = [];
  walk(document_.body, output);
  return output.join("");
}

/**
 * Hovercard previews arrive as trusted server HTML. Strip active content and
 * duplicate ids, and flatten links/buttons so the card only exposes its own
 * explicit actions.
 */
export function sanitizePreview(html: string): string {
  const document_ = new DOMParser().parseFromString(html, "text/html");
  for (const element of Array.from(document_.body.querySelectorAll("*"))) {
    if (DROP_PREVIEW_TAGS.has(element.tagName)) {
      element.remove();
      continue;
    }
    const tag = element.tagName.toUpperCase();
    element.removeAttribute("id");
    if (!tag.startsWith("MJX-")) {
      element.removeAttribute("style");
    }
    element.removeAttribute("onclick");
    element.removeAttribute("tabindex");
    element.removeAttribute("contenteditable");
    if (tag === "A" || tag === "BUTTON") {
      const span = document_.createElement("span");
      while (element.firstChild) span.append(element.firstChild);
      element.replaceWith(span);
    }
  }
  return document_.body.innerHTML;
}

/** Remove any tags for contexts that must be pure text (titles, labels). */
export function stripTags(html: string): string {
  const document_ = new DOMParser().parseFromString(html, "text/html");
  return document_.body.textContent?.trim() ?? "";
}
