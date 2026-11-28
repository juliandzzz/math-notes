import { ChevronRight } from "lucide-react";
import { Fragment, useEffect, useId, useMemo, useRef, useState } from "react";
import { Link } from "../lib/router";
import { storage } from "../lib/storage";
import type { Manifest, PageSummary } from "../lib/types";
import { LoadingBlock } from "./States";

// A Part's pages arrive in reading order: Core (Overview, chapters, solutions),
// then Extended Notes (Overview, notes, solutions), then References. Both
// blocks share identical `Overview` + numbered-chapter structure, separated by
// non-link division headers.
function divisionHeader(
  page: PageSummary,
  previous: PageSummary | undefined,
): { label: string; separated: boolean } | null {
  const isCore = (p: PageSummary | undefined) =>
    p !== undefined &&
    (p.division === "frontmatter" || p.division === "core" || p.division === "solutions");
  const isExtended = (p: PageSummary | undefined) =>
    p !== undefined && (p.division === "extended" || p.division === "solutions-extended");
  if (isCore(page) && !isCore(previous)) {
    return { label: "Core", separated: false };
  }
  if (isExtended(page) && !isExtended(previous)) {
    return { label: "Extended Notes", separated: previous !== undefined };
  }
  return null;
}

function pageHref(page: PageSummary): string {
  return `/read/${page.slug}`;
}

export function TocSidebar({
  manifest,
  loading,
  error,
  currentSlug,
  currentPartId,
  filter,
  visible,
  onNavigate,
}: {
  manifest: Manifest | null;
  loading: boolean;
  error: Error | null;
  currentSlug: string | null;
  currentPartId: string | null;
  filter: string;
  visible: boolean;
  onNavigate?: () => void;
}) {
  const [expanded, setExpanded] = useState<Record<string, boolean>>(() => storage.tocExpanded());
  const navRef = useRef<HTMLElement>(null);
  const revealedPage = useRef<HTMLElement | null>(null);
  const tocId = useId();

  useEffect(() => {
    storage.setTocExpanded(expanded);
  }, [expanded]);

  useEffect(() => {
    if (!currentPartId) return;
    setExpanded((previous) =>
      previous[currentPartId] ? previous : { ...previous, [currentPartId]: true },
    );
  }, [currentPartId]);

  const currentPartOpen = currentPartId !== null && expanded[currentPartId] === true;
  useEffect(() => {
    if (!currentPartOpen) {
      revealedPage.current = null;
      return;
    }
    if (!visible) return;
    const list = navRef.current;
    const current = list?.querySelector<HTMLElement>('[aria-current="page"]');
    if (!list || !current || current === revealedPage.current) return;

    const reveal = () => {
      revealedPage.current = current;
      const viewport = list.getBoundingClientRect();
      const item = current.getBoundingClientRect();
      if (item.top < viewport.top) list.scrollTop += item.top - viewport.top;
      else if (item.bottom > viewport.bottom) list.scrollTop += item.bottom - viewport.bottom;
    };
    const opening = current.closest(".toc-disclosure")?.getAnimations() ?? [];
    if (opening.length === 0) {
      reveal();
      return;
    }
    let cancelled = false;
    void Promise.allSettled(opening.map((animation) => animation.finished)).then(() => {
      if (!cancelled && current.isConnected) reveal();
    });
    return () => {
      cancelled = true;
    };
  }, [currentSlug, currentPartOpen, manifest, visible]);

  const needle = filter.trim().toLowerCase();

  const visibleParts = useMemo(() => {
    if (!manifest) return [];
    if (!needle) return manifest.parts;
    return manifest.parts
      .map((part) => ({
        ...part,
        pages: part.pages.filter(
          (page) =>
            page.title.toLowerCase().includes(needle) ||
            page.slug.toLowerCase().includes(needle) ||
            part.title.toLowerCase().includes(needle),
        ),
      }))
      .filter((part) => part.pages.length > 0 || part.title.toLowerCase().includes(needle));
  }, [manifest, needle]);

  const togglePart = (id: string) => {
    setExpanded((previous) => ({ ...previous, [id]: !previous[id] }));
  };

  return (
    <nav
      ref={navRef}
      className="toc-scroll"
      data-filtering={needle ? "" : undefined}
      aria-label="Table of contents"
    >
      {loading && !manifest ? (
        <LoadingBlock label="Loading contents…" />
      ) : error && !manifest ? (
        <div className="toc-empty" role="alert">
          Contents failed to load.
          <br />
          {error.message}
        </div>
      ) : visibleParts.length === 0 ? (
        <div className="toc-empty">No parts or pages match “{filter}”.</div>
      ) : (
        visibleParts.map((part) => {
          const isActive = part.id === currentPartId;
          const isOpen = needle.length > 0 || expanded[part.id] === true;
          const pagesId = `${tocId}-${part.id}`;
          return (
            <section
              key={part.id}
              className="toc-part"
              data-active={isActive ? "true" : undefined}
              aria-label={`Part ${part.number}: ${part.title}`}
            >
              <button
                type="button"
                className="toc-part-head"
                onClick={() => togglePart(part.id)}
                aria-expanded={isOpen}
                aria-controls={pagesId}
              >
                <span className="toc-part-number" aria-hidden>
                  {part.number}
                </span>
                <span className="toc-part-title" title={part.title}>
                  {part.title}
                </span>
                <ChevronRight
                  aria-hidden
                  size={12}
                  className="toc-chevron flex-none text-ink-muted"
                />
              </button>
              <div className="toc-disclosure" id={pagesId} inert={!isOpen}>
                <div className="toc-clip">
                  <div className="toc-pages">
                    {part.pages.map((page, index) => {
                      const header = divisionHeader(page, part.pages[index - 1]);
                      return (
                        <Fragment key={page.slug}>
                          {header ? (
                            <div
                              className="toc-division"
                              data-separated={header.separated ? "true" : undefined}
                            >
                              {header.label}
                            </div>
                          ) : null}
                          <Link
                            to={pageHref(page)}
                            className="toc-page"
                            aria-current={page.slug === currentSlug ? "page" : undefined}
                            onClick={onNavigate}
                          >
                            <span className="toc-page-num" aria-hidden>
                              {page.chapter_num ?? "·"}
                            </span>
                            <span>{page.title}</span>
                          </Link>
                        </Fragment>
                      );
                    })}
                  </div>
                </div>
              </div>
            </section>
          );
        })
      )}
    </nav>
  );
}
