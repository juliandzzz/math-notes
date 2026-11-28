import { BookOpen, Braces, ChevronLeft, ChevronRight, ListFilter, Search, X } from "lucide-react";
import { Link } from "../../lib/router";
import type { BlueprintNode, BlueprintPart, BlueprintStatus, PartSummary } from "../../lib/types";
import { formatCount, kindLabel, percent } from "../../lib/utils";
import { FormattedTitle } from "../FormattedTitle";
import { ProgressStack } from "../ProgressStack";
import { StatusPill } from "../StatusPill";

export type StatusFilter = "all" | BlueprintStatus;

export function blueprintNodeHref(node: BlueprintNode): string {
  return `/read/${node.slug}#${encodeURIComponent(node.label)}`;
}

interface BlueprintCoveragePanelProps {
  byPart: BlueprintPart[];
  partId: string;
  selectedPart: PartSummary | null;
  partTotal: number;
  filteredCount: number;
  visible: BlueprintNode[];
  pageSize: number;
  currentPage: number;
  pageCount: number;
  search: string;
  status: StatusFilter;
  leanError: string | null;
  busyLean: string | null;
  onSelectPart: (partId: string) => void;
  onSearchChange: (value: string) => void;
  onStatusChange: (value: StatusFilter) => void;
  onPageChange: (updater: (value: number) => number) => void;
  onOpenLean: (node: BlueprintNode) => void;
}

export function BlueprintCoveragePanel({
  byPart,
  partId,
  selectedPart,
  partTotal,
  filteredCount,
  visible,
  pageSize,
  currentPage,
  pageCount,
  search,
  status,
  leanError,
  busyLean,
  onSelectPart,
  onSearchChange,
  onStatusChange,
  onPageChange,
  onOpenLean,
}: BlueprintCoveragePanelProps) {
  return (
    <div id="blueprint-coverage" role="tabpanel" className="pane-enter mt-5">
      <section aria-labelledby="by-part-heading">
        <div className="section-heading">
          <div>
            <h2 id="by-part-heading">Coverage by part</h2>
            <p className="mt-1">Pick a part to load its results and dependency graph.</p>
          </div>
        </div>
        <div className="divide-y divide-line overflow-hidden rounded-xl border border-line bg-surface">
          {byPart.map((part) => (
            <button
              key={part.part_id}
              type="button"
              className="grid w-full grid-cols-[minmax(0,1fr)_auto] items-center gap-x-4 gap-y-1 px-4 py-3 text-left hover:bg-surface-2 sm:grid-cols-[minmax(0,1.4fr)_minmax(0,1fr)_auto]"
              data-active={partId === part.part_id ? "true" : undefined}
              style={
                partId === part.part_id ? { backgroundColor: "var(--accent-soft)" } : undefined
              }
              onClick={() => onSelectPart(part.part_id)}
            >
              <span className="min-w-0">
                <span className="block text-[0.6875rem] font-semibold tracking-wider text-accent uppercase">
                  Part {part.part_number}
                </span>
                <span className="block truncate font-serif text-[0.9rem] font-semibold text-ink">
                  {part.title}
                </span>
              </span>
              <span className="col-span-2 sm:col-span-1">
                <ProgressStack
                  verified={part.verified}
                  stated={part.stated}
                  informal={part.informal}
                />
                <span className="mt-1 flex flex-wrap gap-x-3 text-[0.6875rem] text-ink-muted">
                  <span>{formatCount(part.verified)} verified</span>
                  <span>{formatCount(part.stated)} stated</span>
                  <span>{formatCount(part.total)} total</span>
                </span>
              </span>
              <span className="text-right font-mono text-[0.7rem] text-ink-muted">
                {part.total > 0 ? `${percent(part.verified, part.total)}%` : "—"}
              </span>
            </button>
          ))}
        </div>
      </section>

      <section className="mt-8" aria-labelledby="results-heading">
        <div className="section-heading">
          <div>
            <h2 id="results-heading">Results</h2>
            <p className="mt-1">
              {formatCount(filteredCount)} matching of {formatCount(partTotal)} labeled results in
              Part {selectedPart?.number}.
            </p>
          </div>
        </div>

        <div className="card mb-3 flex flex-wrap items-center gap-2 p-2.5">
          <div className="relative min-w-48 flex-1">
            <Search
              aria-hidden
              size={14}
              className="pointer-events-none absolute inset-y-0 left-2.5 my-auto text-ink-muted"
            />
            <label htmlFor="blueprint-search" className="sr-only">
              Search results
            </label>
            <input
              id="blueprint-search"
              className="input pl-8"
              value={search}
              onChange={(event) => onSearchChange(event.target.value)}
              placeholder="Search by title, label, number, or kind…"
              type="search"
              autoComplete="off"
            />
            {search ? (
              <button
                type="button"
                className="absolute inset-y-0 right-1.5 my-auto grid size-5 place-items-center rounded text-ink-muted hover:text-ink"
                onClick={() => onSearchChange("")}
                aria-label="Clear search"
              >
                <X aria-hidden size={12} />
              </button>
            ) : null}
          </div>
          <div className="flex items-center gap-1.5">
            <ListFilter aria-hidden size={14} className="text-ink-muted" />
            <label htmlFor="blueprint-status" className="sr-only">
              Filter by formal status
            </label>
            <select
              id="blueprint-status"
              className="select"
              value={status}
              onChange={(event) => onStatusChange(event.target.value as StatusFilter)}
            >
              <option value="all">Any status</option>
              <option value="verified">Verified</option>
              <option value="stated">Stated</option>
              <option value="informal">Informal</option>
            </select>
          </div>
        </div>

        <nav
          aria-label="Results pagination"
          className="mb-2 flex items-center justify-between gap-2 text-[0.6875rem] text-ink-muted"
        >
          <span>
            {filteredCount > 0
              ? `Showing ${currentPage * pageSize + 1}–${Math.min(
                  filteredCount,
                  (currentPage + 1) * pageSize,
                )} of ${formatCount(filteredCount)}`
              : "No rows"}
          </span>
          <div className="flex flex-none items-center gap-1">
            <button
              type="button"
              className="tool-button"
              onClick={() => onPageChange((value) => Math.max(0, value - 1))}
              disabled={currentPage === 0}
            >
              <ChevronLeft aria-hidden size={12} />
              Prev
            </button>
            <span className="min-w-[5ch] px-1 text-center font-mono tabular-nums">
              {currentPage + 1} / {pageCount}
            </span>
            <button
              type="button"
              className="tool-button"
              onClick={() => onPageChange((value) => Math.min(pageCount - 1, value + 1))}
              disabled={currentPage >= pageCount - 1}
            >
              Next
              <ChevronRight aria-hidden size={12} />
            </button>
          </div>
        </nav>

        {leanError ? (
          <p
            className="mb-2 rounded-md border border-warn/30 bg-warn-soft px-3 py-2 text-[0.72rem] text-warn"
            role="alert"
          >
            {leanError}
          </p>
        ) : null}

        <div className="table-shell">
          <table className="data-table">
            <thead>
              <tr>
                <th scope="col">Result</th>
                <th scope="col">Status</th>
                <th scope="col" className="hidden sm:table-cell">
                  Lean
                </th>
                <th scope="col">
                  <span className="sr-only">Actions</span>
                </th>
              </tr>
            </thead>
            <tbody>
              {visible.map((node) => (
                <tr key={node.label}>
                  <td>
                    <div className="flex items-start gap-2">
                      <i className="status-dot mt-1.5" data-status={node.status} aria-hidden />
                      <div className="min-w-0">
                        <div className="row-title">
                          <span className="text-[0.6875rem] font-semibold tracking-wide text-ink-muted uppercase">
                            {kindLabel(node.kind)} {node.number ?? ""}
                          </span>{" "}
                          <FormattedTitle text={node.title} />
                        </div>
                        <div className="row-sub font-mono">{node.label}</div>
                      </div>
                    </div>
                  </td>
                  <td>
                    <StatusPill status={node.status} />
                  </td>
                  <td className="hidden sm:table-cell">
                    {node.lean_decls.length > 0 ? (
                      <span className="font-mono text-[0.6875rem] text-ink-muted">
                        {node.lean_decls.length} decl{node.lean_decls.length === 1 ? "" : "s"}
                      </span>
                    ) : (
                      <span className="text-[0.6875rem] text-ink-muted">—</span>
                    )}
                  </td>
                  <td>
                    <div className="flex items-center justify-end gap-1">
                      <Link
                        to={blueprintNodeHref(node)}
                        className="tool-button"
                        title="Read in the textbook"
                      >
                        <BookOpen aria-hidden size={11} />
                        Read
                      </Link>
                      {node.lean_decls.length > 0 ? (
                        <button
                          type="button"
                          className="tool-button"
                          onClick={() => onOpenLean(node)}
                          disabled={busyLean !== null}
                          title={node.lean_decls[0]}
                        >
                          <Braces aria-hidden size={11} />
                          {busyLean === node.label ? "Opening…" : "Lean"}
                        </button>
                      ) : null}
                    </div>
                  </td>
                </tr>
              ))}
              {visible.length === 0 ? (
                <tr>
                  <td colSpan={4}>
                    <div className="state-block py-10">
                      <h2>No results match these filters</h2>
                      <p>Clear the search or widen the status filter.</p>
                    </div>
                  </td>
                </tr>
              ) : null}
            </tbody>
          </table>
        </div>
      </section>
    </div>
  );
}
