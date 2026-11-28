import {
  type CSSProperties,
  type MouseEvent as ReactMouseEvent,
  useEffect,
  useEffectEvent,
  useLayoutEffect,
  useRef,
} from "react";
import { copyReadingMath } from "../lib/copyReadingMath";
import { decorateReadingContainer, syncMathLayoutInScope } from "../lib/readingDom";
import { hrefToAppPath, isAppHref, Link, scrollToAnchor, useRouter } from "../lib/router";
import { recordLastPage, storage } from "../lib/storage";
import type { PagePayload } from "../lib/types";
import { useReferencePreview } from "./Hovercard";

interface ReadingPaneProps {
  page: PagePayload;
  fontSize: number;
  documentScroll: boolean;
  onActiveHeading: (slug: string, id: string) => void;
  onOpenLeanLabel: (label: string) => void;
  onOpenLeanDecl: (name: string) => void;
  onOpenLeanRegion: (path: string, region: string) => void;
}

export function ReadingPane({
  page,
  fontSize,
  documentScroll,
  onActiveHeading,
  onOpenLeanLabel,
  onOpenLeanDecl,
  onOpenLeanRegion,
}: ReadingPaneProps) {
  const router = useRouter();
  const scrollRef = useRef<HTMLDivElement>(null);
  const contentRef = useRef<HTMLDivElement>(null);
  const saveTimer = useRef<number | null>(null);
  const {
    referenceEvents,
    activate,
    close: closePreview,
    card,
  } = useReferencePreview(onOpenLeanLabel);
  const remeasureRef = useRef<() => void>(() => {});
  const readDocumentScroll = useEffectEvent(() => documentScroll);

  useLayoutEffect(() => {
    const container = contentRef.current;
    if (!container) return;
    container.innerHTML = page.html;
    decorateReadingContainer(container, page);
    let cancelled = false;
    void document.fonts?.ready.then(() => {
      if (cancelled) return;
      remeasureRef.current();
    });
    return () => {
      cancelled = true;
    };
  }, [page.slug, page.html, page.lean_labels]);

  useEffect(() => {
    void fontSize;
    remeasureRef.current();
  }, [fontSize]);

  useLayoutEffect(() => {
    const scroller = scrollRef.current;
    if (!scroller) return;
    const useWindow = readDocumentScroll();
    if (router.location.hash) {
      const scope = useWindow ? contentRef.current : scroller;
      let frame2 = 0;
      const frame1 = requestAnimationFrame(() => {
        scrollToAnchor(router.location.hash, scope);
        // Re-align once after `content-visibility: auto` reveals blocks above the anchor.
        frame2 = requestAnimationFrame(() => {
          scrollToAnchor(router.location.hash, scope);
        });
      });
      return () => {
        cancelAnimationFrame(frame1);
        if (frame2) cancelAnimationFrame(frame2);
      };
    }
    if (router.location.kind === "pop") {
      const saved = storage.scrollPosition(page.slug);
      if (useWindow) window.scrollTo({ top: saved, left: 0, behavior: "instant" });
      else scroller.scrollTop = saved;
    } else {
      if (useWindow) window.scrollTo({ top: 0, left: 0, behavior: "instant" });
      else scroller.scrollTop = 0;
    }
  }, [page.slug, page.html, router.location.hash, router.location.navId, router.location.kind]);

  useEffect(() => {
    recordLastPage({
      slug: page.slug,
      title: page.title,
      part_number: page.part_number,
      part_title: page.part_title,
    });
  }, [page.slug, page.title, page.part_number, page.part_title]);

  useLayoutEffect(() => {
    closePreview();
  }, [page.slug, page.html, page.lean_labels, router.location.navId, closePreview]);

  useEffect(() => {
    return () => {
      if (saveTimer.current) window.clearTimeout(saveTimer.current);
    };
  }, []);

  useEffect(() => {
    const scroller = scrollRef.current;
    const container = contentRef.current;
    if (!scroller || !container) return;
    // Scroll ticks use cached offsets; only layout changes remeasure headings.
    const positions: { id: string; offset: number }[] = [];
    let chromeOffset = 104;
    const measure = () => {
      positions.length = 0;
      if (documentScroll) {
        chromeOffset = container.getBoundingClientRect().top + window.scrollY;
        for (const heading of page.headings) {
          if (!heading.id) continue;
          const element = container.querySelector<HTMLElement>(`#${CSS.escape(heading.id)}`);
          if (!element) continue;
          positions.push({
            id: heading.id,
            offset: element.getBoundingClientRect().top + window.scrollY,
          });
        }
      } else {
        const scrollerTop = scroller.getBoundingClientRect().top - scroller.scrollTop;
        for (const heading of page.headings) {
          if (!heading.id) continue;
          const element = container.querySelector<HTMLElement>(`#${CSS.escape(heading.id)}`);
          if (!element) continue;
          positions.push({
            id: heading.id,
            offset: element.getBoundingClientRect().top - scrollerTop,
          });
        }
      }
    };
    let frame = 0;
    const update = () => {
      frame = 0;
      const scrollTop = documentScroll ? window.scrollY : scroller.scrollTop;
      const threshold = scrollTop + (documentScroll ? chromeOffset + 96 : 96);
      let active: string | null = null;
      for (const entry of positions) {
        if (entry.offset <= threshold) active = entry.id;
        else break;
      }
      const next = active ?? page.headings[0]?.id;
      if (next) onActiveHeading(page.slug, next);
    };
    const schedule = () => {
      if (!frame) frame = requestAnimationFrame(update);
    };
    const onScrollEvent = () => {
      schedule();
      if (saveTimer.current) window.clearTimeout(saveTimer.current);
      saveTimer.current = window.setTimeout(() => {
        storage.setScrollPosition(page.slug, documentScroll ? window.scrollY : scroller.scrollTop);
      }, 220);
    };
    measure();
    update();
    let layoutEpoch = 1;
    const syncedEpoch = new WeakMap<HTMLElement, number>();
    const visibleMathBlocks = new Set<HTMLElement>();
    const syncBlockIfNeeded = (block: HTMLElement) => {
      if (syncedEpoch.get(block) === layoutEpoch) return;
      syncedEpoch.set(block, layoutEpoch);
      syncMathLayoutInScope(block);
    };
    const resyncVisibleMath = () => {
      layoutEpoch += 1;
      for (const block of visibleMathBlocks) {
        syncBlockIfNeeded(block);
      }
    };
    const mathObserver = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          const block = entry.target as HTMLElement;
          if (entry.isIntersecting) {
            visibleMathBlocks.add(block);
            syncBlockIfNeeded(block);
          } else {
            visibleMathBlocks.delete(block);
          }
        }
      },
      {
        root: documentScroll ? null : scroller,
        rootMargin: "320px 0px",
      },
    );
    for (const child of Array.from(container.children)) {
      if (!(child instanceof HTMLElement)) continue;
      if (
        child.classList.contains("reading-math-wrap") ||
        child.querySelector('mjx-container[jax="CHTML"], .reading-math-wrap')
      ) {
        mathObserver.observe(child);
      }
    }
    remeasureRef.current = () => {
      resyncVisibleMath();
      measure();
      schedule();
    };
    const scrollTarget: EventTarget = documentScroll ? window : scroller;
    scrollTarget.addEventListener("scroll", onScrollEvent, { passive: true });
    let lastWidth = documentScroll ? window.innerWidth : scroller.clientWidth;
    let lastHeight = container.scrollHeight;
    const observer = new ResizeObserver(() => {
      schedule();
      const nextWidth = documentScroll ? window.innerWidth : scroller.clientWidth;
      const nextHeight = container.scrollHeight;
      if (nextWidth !== lastWidth) {
        lastWidth = nextWidth;
        lastHeight = nextHeight;
        resyncVisibleMath();
        measure();
      } else if (nextHeight !== lastHeight) {
        lastHeight = nextHeight;
        measure();
      }
    });
    observer.observe(container);
    observer.observe(scroller);
    const onResize = () => {
      if (!documentScroll) return;
      schedule();
      if (window.innerWidth !== lastWidth) {
        lastWidth = window.innerWidth;
        resyncVisibleMath();
        measure();
      }
    };
    window.addEventListener("resize", onResize, { passive: true });
    return () => {
      scrollTarget.removeEventListener("scroll", onScrollEvent);
      window.removeEventListener("resize", onResize);
      mathObserver.disconnect();
      observer.disconnect();
      if (frame) cancelAnimationFrame(frame);
      remeasureRef.current = () => {};
    };
  }, [page.headings, page.slug, page.html, documentScroll, onActiveHeading]);

  const onClick = (event: ReactMouseEvent<HTMLDivElement>) => {
    if (!(event.target instanceof Element)) return;
    const target = event.target;

    const badge = target.closest<HTMLElement>("[data-lean-label]");
    if (badge?.dataset.leanLabel) {
      event.preventDefault();
      closePreview();
      onOpenLeanLabel(badge.dataset.leanLabel);
      return;
    }

    const inlineRef = target.closest<HTMLElement>(".lean-inline-ref[data-lean-decl]");
    if (inlineRef?.dataset.leanDecl) {
      event.preventDefault();
      closePreview();
      onOpenLeanDecl(inlineRef.dataset.leanDecl);
      return;
    }

    const snippetAction = target.closest<HTMLElement>(".lean-snippet-action");
    if (snippetAction?.dataset.leanPath && snippetAction.dataset.leanRegion) {
      event.preventDefault();
      closePreview();
      onOpenLeanRegion(snippetAction.dataset.leanPath, snippetAction.dataset.leanRegion);
      return;
    }

    if (event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) {
      return;
    }

    const anchor = target.closest<HTMLAnchorElement>("a[href]");
    if (!anchor) return;
    if (anchor.target === "_blank" || anchor.hasAttribute("download")) return;
    const href = anchor.getAttribute("href");
    if (!href) return;
    if (activate(anchor)) {
      event.preventDefault();
      return;
    }
    closePreview();

    if (href.startsWith("#")) {
      event.preventDefault();
      const dest = `${router.location.pathname}${router.location.search}${href}`;
      router.navigate(dest);
      if (anchor.classList.contains("env-anchor")) {
        const full = `${window.location.origin}${dest}`;
        void navigator.clipboard?.writeText(full).then(
          () => {
            anchor.dataset.copied = "true";
            window.setTimeout(() => delete anchor.dataset.copied, 1400);
          },
          () => undefined,
        );
      }
      return;
    }
    if (!isAppHref(href)) return;
    event.preventDefault();
    router.navigate(hrefToAppPath(anchor));
  };

  return (
    <div className="reader-pane-wrap">
      <div ref={scrollRef} className="reader-scroll" tabIndex={-1} id="reading-scroll">
        <div
          key={page.slug}
          className="reader-main-col page-enter"
          style={{ "--reader-font-size": `${fontSize / 16}rem` } as CSSProperties}
        >
          {page.part_number ? (
            <p className="chapter-running-head">
              <span>Part {page.part_number}</span> {page.part_title}
              {page.division === "extended" || page.division === "solutions-extended"
                ? " · Extended Notes"
                : ""}
            </p>
          ) : null}
          <article
            ref={contentRef}
            className="reading-surface"
            aria-label={page.title}
            onClick={onClick}
            onCopy={copyReadingMath}
            {...referenceEvents}
          />

          {page.prev || page.next ? (
            <nav className="chapter-nav" aria-label="Adjacent pages">
              {page.prev ? (
                <Link to={`/read/${page.prev.slug}`} rel="prev">
                  <span className="chapter-nav-direction">← Previous</span>
                  <span>{page.prev.title}</span>
                </Link>
              ) : null}
              {page.next ? (
                <Link to={`/read/${page.next.slug}`} rel="next">
                  <span className="chapter-nav-direction">Next →</span>
                  <span>{page.next.title}</span>
                </Link>
              ) : null}
            </nav>
          ) : null}
        </div>
      </div>

      {card}
    </div>
  );
}
