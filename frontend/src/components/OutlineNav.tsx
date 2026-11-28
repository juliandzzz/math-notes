import { useSyncExternalStore } from "react";
import type { ActiveHeadingStore } from "../lib/activeHeading";
import { Link } from "../lib/router";
import type { Heading } from "../lib/types";

/** Headings worth listing: a list with a single entry tells the reader nothing. */
export function outlineItems(headings: Heading[]): Heading[] {
  const items = headings.filter(
    (heading) => heading.id !== "" && heading.level >= 2 && heading.level <= 4,
  );
  return items.length >= 2 ? items : [];
}

/** The headings in the chapter currently shown in the reader. */
export function OutlineNav({
  slug,
  headings,
  headingStore,
  onNavigate,
}: {
  slug: string;
  headings: Heading[];
  headingStore: ActiveHeadingStore;
  onNavigate?: () => void;
}) {
  const currentHeading = useSyncExternalStore(headingStore.subscribe, headingStore.getSnapshot);
  const activeId = currentHeading?.slug === slug ? currentHeading.id : null;
  const items = outlineItems(headings);
  if (items.length === 0) {
    return <p className="outline-empty">This chapter has no sections to list.</p>;
  }
  return (
    <nav className="outline-nav" aria-label="Sections in this chapter">
      {items.map((heading) => (
        <Link
          key={heading.id}
          to={`/read/${slug}#${heading.id}`}
          className="outline-link"
          aria-current={heading.id === activeId ? "location" : undefined}
          onClick={onNavigate}
          style={{
            paddingInlineStart: `${0.38 + Math.max(0, heading.level - 2) * 0.6}rem`,
          }}
        >
          {heading.text}
        </Link>
      ))}
    </nav>
  );
}
