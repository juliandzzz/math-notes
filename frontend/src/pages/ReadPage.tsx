import { lazy, Suspense, useEffect, useState } from "react";
import { Group, Panel, Separator } from "react-resizable-panels";
import { Drawer } from "../components/Drawer";
import { useInspector } from "../components/lean/InspectorContext";
import { ReaderNav, type ReaderNavTab } from "../components/ReaderNav";
import { ReaderSettings } from "../components/ReaderSettings";
import { ReadingPane } from "../components/ReadingPane";
import { ErrorBlock, LoadingBlock } from "../components/States";
import { createActiveHeadingStore } from "../lib/activeHeading";
import { api, loadManifest } from "../lib/api";
import { useDelayedTrue, useDocumentTitle, useQuery } from "../lib/hooks";
import { prefetchPage } from "../lib/prefetch";
import { Link } from "../lib/router";
import { storage } from "../lib/storage";

// The inspector only mounts once a Lean badge or reference is opened, so its code (source
// view, infoview, tooltips) loads then rather than with the chapter.
const LeanInspector = lazy(() =>
  import("../components/lean/LeanInspector").then((module) => ({ default: module.LeanInspector })),
);

function InspectorPane() {
  return (
    <Suspense fallback={<LoadingBlock label="Loading the Lean inspector…" />}>
      <LeanInspector />
    </Suspense>
  );
}

function ReaderSkeleton() {
  return (
    <div className="w-full px-5 py-12 sm:px-10" aria-busy="true" aria-live="polite">
      <span className="sr-only">Loading chapter…</span>
      <div className="skeleton mb-4 h-2.5 w-24" />
      <div className="skeleton mb-8 h-9 w-3/4" />
      <div className="space-y-3">
        {Array.from({ length: 14 }, (_, index) => (
          <div
            key={index}
            className="skeleton h-3"
            style={{
              inlineSize: `${[96, 88, 94, 72, 90, 85, 97, 66, 92, 89, 80, 95, 70, 87][index]}%`,
            }}
          />
        ))}
      </div>
    </div>
  );
}

interface ReadPageProps {
  slug: string;
  isDesktop: boolean;
  canCompareSideBySide: boolean;
  compareSideBySide: boolean;
  outlineDocked: boolean;
  navOpen: boolean;
  navDrawer: boolean;
  onCloseNavDrawer: () => void;
  settingsOpen: boolean;
  onCloseSettings: () => void;
}

export function ReadPage({
  slug,
  isDesktop,
  canCompareSideBySide,
  compareSideBySide,
  outlineDocked,
  navOpen,
  navDrawer,
  onCloseNavDrawer,
  settingsOpen,
  onCloseSettings,
}: ReadPageProps) {
  const inspector = useInspector();
  const showOutlinePane = outlineDocked && navOpen;
  const [navTab, setNavTab] = useState<ReaderNavTab>("book");
  const [headingStore] = useState(createActiveHeadingStore);
  const [fontSize, setFontSize] = useState(() => storage.readerFontSize());

  const pageQuery = useQuery(`page:${slug}`, (signal) => api.page(slug, signal));
  const manifestQuery = useQuery("manifest", loadManifest);
  // Keep the previously loaded chapter visible while the next chapter fetches so
  // switching chapters never flashes a skeleton screen.
  const page = pageQuery.data;
  const isSwitching = pageQuery.loading && page !== null && page.slug !== slug;
  const showProgress = useDelayedTrue(isSwitching, 140);

  useDocumentTitle(page?.title ?? "Reader");

  // Gently prefetch adjacent chapters on idle so Previous / Next feel instantaneous.
  useEffect(() => {
    if (!page || page.slug !== slug) return;
    const nextSlug = page.next?.slug;
    const prevSlug = page.prev?.slug;
    if (!nextSlug && !prevSlug) return;
    const run = () => {
      if (nextSlug) prefetchPage(nextSlug);
      if (prevSlug) prefetchPage(prevSlug);
    };
    if (typeof window.requestIdleCallback === "function") {
      const id = window.requestIdleCallback(run, { timeout: 1500 });
      return () => window.cancelIdleCallback(id);
    }
    const timer = window.setTimeout(run, 400);
    return () => window.clearTimeout(timer);
  }, [page, slug]);

  const setReaderFontSize = (value: number) => {
    setFontSize(value);
    storage.setReaderFontSize(value);
  };

  const readerContent = pageQuery.error ? (
    <div
      className={
        isDesktop
          ? "flex h-full items-center justify-center overflow-auto"
          : "flex min-h-[60vh] items-center justify-center"
      }
    >
      <ErrorBlock
        title={
          pageQuery.error.message.includes("404") ? "Chapter not found" : "Could not load chapter"
        }
        message={pageQuery.error.message}
        onRetry={pageQuery.retry}
      >
        <Link to="/" className="btn">
          Back to contents
        </Link>
      </ErrorBlock>
    </div>
  ) : page ? (
    <ReadingPane
      page={page}
      fontSize={fontSize}
      documentScroll={!isDesktop}
      onActiveHeading={headingStore.publish}
      onOpenLeanLabel={inspector.openLabel}
      onOpenLeanDecl={inspector.openDecl}
      onOpenLeanRegion={inspector.openRegion}
    />
  ) : (
    <div className={isDesktop ? "h-full overflow-auto" : ""}>
      <ReaderSkeleton />
    </div>
  );

  const nav = (
    <ReaderNav
      manifest={manifestQuery.data}
      loading={manifestQuery.loading}
      error={manifestQuery.error}
      currentPartId={page?.part_id ?? null}
      slug={page?.slug ?? slug}
      headings={page?.headings ?? []}
      headingStore={headingStore}
      tab={navTab}
      onTabChange={setNavTab}
      onNavigate={onCloseNavDrawer}
    />
  );

  return (
    <>
      <main id="main-content" className="reader-shell">
        {showProgress ? (
          <div className="route-progress" role="status" aria-label="Loading chapter" />
        ) : null}
        <div className="reader-main">
          {isDesktop ? (
            <Group orientation="horizontal" className="reader-group">
              {showOutlinePane ? (
                <Panel
                  key="nav"
                  id="nav"
                  defaultSize="18%"
                  minSize="14%"
                  maxSize="34%"
                  className="reader-panel pane-enter"
                >
                  {nav}
                </Panel>
              ) : null}
              {showOutlinePane ? (
                <Separator key="nav-separator" className="reader-separator" />
              ) : null}
              <Panel
                key="reader"
                id="reader"
                defaultSize={compareSideBySide ? "64%" : showOutlinePane ? "82%" : "100%"}
                minSize="28%"
                className="reader-panel"
              >
                <div className="relative h-full min-h-0">{readerContent}</div>
              </Panel>
              {compareSideBySide ? (
                <Separator key="lean-separator" className="reader-separator" />
              ) : null}
              {compareSideBySide ? (
                <Panel
                  key="lean"
                  id="lean"
                  defaultSize="36%"
                  minSize="20%"
                  maxSize="55%"
                  className="reader-panel pane-enter"
                >
                  <InspectorPane />
                </Panel>
              ) : null}
            </Group>
          ) : (
            <div className="w-full min-w-0 flex-1">{readerContent}</div>
          )}
        </div>
      </main>

      <Drawer open={navDrawer} side="left" title="Contents" onClose={onCloseNavDrawer}>
        {nav}
      </Drawer>

      <Drawer
        open={!canCompareSideBySide && inspector.open}
        side="right"
        title="Lean inspector"
        hideHeader
        onClose={inspector.close}
      >
        <InspectorPane />
      </Drawer>

      <ReaderSettings
        open={settingsOpen}
        onClose={onCloseSettings}
        fontSize={fontSize}
        onFontSize={setReaderFontSize}
      />
    </>
  );
}
