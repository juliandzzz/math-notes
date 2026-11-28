import { BookOpen, ChartBar, Network } from "lucide-react";
import { useEffect, useMemo, useState } from "react";
import {
  BlueprintCoveragePanel,
  type StatusFilter,
} from "../components/blueprint/BlueprintCoveragePanel";
import { BlueprintGraphPanel } from "../components/blueprint/BlueprintGraphPanel";
import { ProgressStack } from "../components/ProgressStack";
import { ErrorBlock, LoadingBlock } from "../components/States";
import { api, loadManifest } from "../lib/api";
import { useDelayedTrue, useDocumentTitle, useQuery } from "../lib/hooks";
import { useNavigate, useQueryParam } from "../lib/router";
import type { BlueprintNode } from "../lib/types";
import { formatCount, percent } from "../lib/utils";

const PAGE_SIZE = 60;
type Tab = "coverage" | "graph";

export function BlueprintPage() {
  const navigate = useNavigate();
  const initialTab = useQueryParam("tab");
  const initialPart = useQueryParam("part");
  const [tab, setTab] = useState<Tab>(initialTab === "graph" ? "graph" : "coverage");
  const [requestedPart, setRequestedPart] = useState(initialPart ?? "");
  const [status, setStatus] = useState<StatusFilter>("all");
  const [search, setSearch] = useState("");
  const [pageIndex, setPageIndex] = useState(0);
  const [selectedLabel, setSelectedLabel] = useState<string | null>(null);
  const [focusId, setFocusId] = useState<string | null>(null);
  const [includeIsolated, setIncludeIsolated] = useState(false);
  const [busyLean, setBusyLean] = useState<string | null>(null);
  const [leanError, setLeanError] = useState<string | null>(null);
  useDocumentTitle("Blueprint");

  // The part list comes from the manifest the header and sidebar already load, so the
  // selector renders before any blueprint payload arrives.
  const manifestQuery = useQuery("manifest", loadManifest);
  const parts = manifestQuery.data?.parts ?? [];
  const selectedPart = parts.find((part) => part.id === requestedPart) ?? parts[0] ?? null;
  const partId = selectedPart?.id ?? "";

  // One part at a time: the whole graph is 1.2 MB, and the page renders a single part.
  const query = useQuery(
    `blueprint:${partId}`,
    (signal) => api.blueprint(partId, signal),
    partId !== "",
  );
  const data = query.data;

  const selectPart = (next: string) => {
    setRequestedPart(next);
    setSelectedLabel(null);
    setFocusId(null);
  };

  const filtered = useMemo(() => {
    if (!data) return [];
    const needle = search.trim().toLowerCase();
    return data.nodes.filter((node) => {
      if (status !== "all" && node.status !== status) return false;
      if (!needle) return true;
      return [node.title, node.label, node.kind, node.number ?? ""].some((value) =>
        value.toLowerCase().includes(needle),
      );
    });
  }, [data, status, search]);

  useEffect(() => {
    setPageIndex(0);
  }, [partId, status, search]);

  const pageCount = Math.max(1, Math.ceil(filtered.length / PAGE_SIZE));
  const currentPage = Math.min(pageIndex, pageCount - 1);
  const visible = filtered.slice(currentPage * PAGE_SIZE, (currentPage + 1) * PAGE_SIZE);
  const selectedNode = data?.nodes.find((node) => node.label === selectedLabel) ?? null;

  const openLean = async (node: BlueprintNode) => {
    const decl = node.lean_decls[0];
    if (!decl) return;
    setBusyLean(node.label);
    setLeanError(null);
    try {
      const response = await api.leanDecl(decl);
      navigate(
        `/lean/${encodeURIComponent(response.decl.module)}?decl=${encodeURIComponent(decl)}`,
      );
    } catch (error) {
      setLeanError(error instanceof Error ? error.message : "Could not load the Lean declaration.");
    }
    setBusyLean(null);
  };

  const showSwitchingProgress = useDelayedTrue(query.loading && Boolean(data), 140);

  if ((manifestQuery.loading && !manifestQuery.data) || (query.loading && !data)) {
    return (
      <div className="page-wrap">
        <LoadingBlock label="Loading the blueprint…" />
      </div>
    );
  }

  const failure = manifestQuery.error ?? query.error;
  if (failure || !data) {
    return (
      <div className="page-wrap">
        <ErrorBlock
          title="Blueprint unavailable"
          message={failure?.message ?? "No blueprint data was returned."}
          onRetry={() => {
            manifestQuery.retry();
            query.retry();
          }}
        />
      </div>
    );
  }

  const summary = data.summary;
  const coverage = percent(summary.verified, summary.total);
  const partTotal = data.nodes.length;

  return (
    <div className="page-wrap page-enter relative">
      {showSwitchingProgress ? (
        <div className="route-progress" role="status" aria-label="Loading blueprint part" />
      ) : null}
      <header className="flex flex-wrap items-end justify-between gap-6">
        <div>
          <p className="eyebrow">
            <Network aria-hidden size={13} />
            Blueprint
          </p>
          <h1 className="display-title mt-3 text-[clamp(2rem,4.6vw,3.3rem)]">
            Coverage, dependencies, and formal status
          </h1>
          <p className="lede mt-3 max-w-3xl text-[0.98rem]">
            Every labeled definition, theorem, and exercise in the book, with its Lean status and
            its place in the dependency graph. Pick a part to see its results and the dependencies
            between them.
          </p>
        </div>
        <a href="/downloads/math-notes.pdf" className="btn">
          <BookOpen aria-hidden size={14} />
          PDF edition
        </a>
      </header>

      <section
        className="mt-6 grid gap-3 sm:grid-cols-2 xl:grid-cols-4"
        aria-label="Coverage summary"
      >
        {[
          { label: "Labeled results", value: summary.total, tone: "text-ink" },
          { label: "Verified", value: summary.verified, tone: "text-ok" },
          { label: "Stated", value: summary.stated, tone: "text-warn" },
          { label: "Informal", value: summary.informal, tone: "text-informal" },
        ].map((item) => (
          <div key={item.label} className="card p-4">
            <div className={`stat-value ${item.tone}`}>{formatCount(item.value)}</div>
            <div className="stat-label mt-1">{item.label}</div>
          </div>
        ))}
      </section>

      <section
        className="card mt-3 flex flex-wrap items-center gap-5 p-4 sm:p-5"
        aria-label="Overall formal coverage"
      >
        <div className="min-w-36">
          <div className="text-[0.6875rem] font-semibold tracking-[0.09em] text-ink-muted uppercase">
            Verified coverage
          </div>
          <div className="mt-1 flex items-baseline gap-2">
            <span className="font-serif text-3xl font-semibold tabular-nums text-ok">
              {coverage}%
            </span>
            <span className="text-[0.6875rem] text-ink-muted">
              of {formatCount(summary.total)} results
            </span>
          </div>
        </div>
        <div className="min-w-48 flex-1">
          <ProgressStack
            verified={summary.verified}
            stated={summary.stated}
            informal={summary.informal}
            className="h-2"
          />
          <div className="mt-2 flex flex-wrap gap-x-4 gap-y-1 text-[0.6875rem] text-ink-muted">
            <span className="flex items-center gap-1">
              <i className="status-dot" data-status="verified" /> {formatCount(summary.verified)}{" "}
              verified
            </span>
            <span className="flex items-center gap-1">
              <i className="status-dot" data-status="stated" /> {formatCount(summary.stated)} stated
            </span>
            <span className="flex items-center gap-1">
              <i className="status-dot" data-status="informal" /> {formatCount(summary.informal)}{" "}
              informal
            </span>
          </div>
        </div>
      </section>

      <div
        className="mt-6 flex flex-wrap items-center gap-1 border-b border-line"
        role="tablist"
        aria-label="Blueprint views"
      >
        <button
          type="button"
          role="tab"
          aria-selected={tab === "coverage"}
          aria-controls="blueprint-coverage"
          className="blueprint-tab border-b-2 px-3 py-2 text-[0.78rem] font-semibold"
          style={{
            borderColor: tab === "coverage" ? "var(--accent)" : "transparent",
            color: tab === "coverage" ? "var(--accent)" : "var(--ink-muted)",
          }}
          onClick={() => setTab("coverage")}
        >
          <ChartBar aria-hidden size={14} className="mr-1 inline" />
          Coverage
        </button>
        <button
          type="button"
          role="tab"
          aria-selected={tab === "graph"}
          aria-controls="blueprint-graph"
          className="blueprint-tab border-b-2 px-3 py-2 text-[0.78rem] font-semibold"
          style={{
            borderColor: tab === "graph" ? "var(--accent)" : "transparent",
            color: tab === "graph" ? "var(--accent)" : "var(--ink-muted)",
          }}
          onClick={() => setTab("graph")}
        >
          <Network aria-hidden size={14} className="mr-1 inline" />
          Dependency graph
        </button>
      </div>

      {tab === "coverage" ? (
        <BlueprintCoveragePanel
          byPart={data.by_part}
          partId={partId}
          selectedPart={selectedPart}
          partTotal={partTotal}
          filteredCount={filtered.length}
          visible={visible}
          pageSize={PAGE_SIZE}
          currentPage={currentPage}
          pageCount={pageCount}
          search={search}
          status={status}
          leanError={leanError}
          busyLean={busyLean}
          onSelectPart={selectPart}
          onSearchChange={setSearch}
          onStatusChange={setStatus}
          onPageChange={setPageIndex}
          onOpenLean={(node) => void openLean(node)}
        />
      ) : (
        <BlueprintGraphPanel
          byPart={data.by_part}
          nodes={data.nodes}
          edges={data.edges}
          partId={partId}
          selectedPart={selectedPart}
          selectedLabel={selectedLabel}
          selectedNode={selectedNode}
          focusId={focusId}
          includeIsolated={includeIsolated}
          busyLean={busyLean}
          onSelectPart={selectPart}
          onSelectLabel={setSelectedLabel}
          onFocusId={setFocusId}
          onIncludeIsolatedChange={setIncludeIsolated}
          onOpenLean={(node) => void openLean(node)}
        />
      )}
    </div>
  );
}
