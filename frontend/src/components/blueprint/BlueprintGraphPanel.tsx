import { BookOpen, Braces, Focus, Table2, X } from "lucide-react";
import { Link } from "../../lib/router";
import type { BlueprintEdge, BlueprintNode, BlueprintPart, PartSummary } from "../../lib/types";
import { kindLabel } from "../../lib/utils";
import { FormattedTitle } from "../FormattedTitle";
import { GraphView } from "../GraphView";
import { StatusPill } from "../StatusPill";
import { blueprintNodeHref } from "./BlueprintCoveragePanel";

interface BlueprintGraphPanelProps {
  byPart: BlueprintPart[];
  nodes: BlueprintNode[];
  edges: BlueprintEdge[];
  partId: string;
  selectedPart: PartSummary | null;
  selectedLabel: string | null;
  selectedNode: BlueprintNode | null;
  focusId: string | null;
  includeIsolated: boolean;
  busyLean: string | null;
  onSelectPart: (partId: string) => void;
  onSelectLabel: (label: string | null) => void;
  onFocusId: (label: string | null) => void;
  onIncludeIsolatedChange: (value: boolean) => void;
  onOpenLean: (node: BlueprintNode) => void;
}

export function BlueprintGraphPanel({
  byPart,
  nodes,
  edges,
  partId,
  selectedPart,
  selectedLabel,
  selectedNode,
  focusId,
  includeIsolated,
  busyLean,
  onSelectPart,
  onSelectLabel,
  onFocusId,
  onIncludeIsolatedChange,
  onOpenLean,
}: BlueprintGraphPanelProps) {
  return (
    <div id="blueprint-graph" role="tabpanel" className="pane-enter mt-5">
      <div className="card mb-3 flex flex-wrap items-center gap-2 p-2.5">
        <Table2 aria-hidden size={14} className="text-ink-muted" />
        <label htmlFor="graph-part" className="text-[0.7rem] font-semibold text-ink-soft">
          Part
        </label>
        <select
          id="graph-part"
          className="select"
          value={partId}
          onChange={(event) => onSelectPart(event.target.value)}
        >
          {byPart.map((part) => (
            <option key={part.part_id} value={part.part_id}>
              Part {part.part_number} — {part.title}
            </option>
          ))}
        </select>
        {focusId ? (
          <button
            type="button"
            className="tool-button"
            onClick={() => {
              onFocusId(null);
              onSelectLabel(null);
            }}
          >
            <X aria-hidden size={11} />
            Clear neighborhood
          </button>
        ) : (
          <span className="text-[0.6875rem] text-ink-muted">
            Select any node to inspect it, then focus its neighborhood.
          </span>
        )}
        <label className="ml-auto inline-flex cursor-pointer items-center gap-1.5 text-[0.7rem] text-ink-soft">
          <input
            type="checkbox"
            checked={includeIsolated}
            onChange={(event) => onIncludeIsolatedChange(event.target.checked)}
            className="accent-accent"
          />
          Include standalone nodes
        </label>
      </div>

      <GraphView
        nodes={nodes}
        edges={edges}
        partId={partId}
        focusId={focusId}
        selectedId={selectedLabel}
        includeIsolated={includeIsolated}
        onSelect={(node) => onSelectLabel(node?.label ?? null)}
        onFocusNode={(label) => onFocusId(label)}
      />

      {selectedNode ? (
        <div className="graph-detail">
          <div className="flex flex-wrap items-center gap-2">
            <StatusPill status={selectedNode.status} />
            <span className="text-[0.6875rem] font-semibold tracking-wide text-ink-muted uppercase">
              {kindLabel(selectedNode.kind)} {selectedNode.number ?? ""}
            </span>
            <span className="font-mono text-[0.6875rem] text-ink-muted">{selectedNode.label}</span>
            <span className="ml-auto text-[0.6875rem] text-ink-muted">
              Part {selectedPart?.number} — {selectedPart?.title}
            </span>
          </div>
          <h2 className="font-serif text-[1.05rem] font-semibold text-ink">
            <FormattedTitle text={selectedNode.title} />
          </h2>
          <div className="flex flex-wrap items-center gap-2">
            <Link to={blueprintNodeHref(selectedNode)} className="btn">
              <BookOpen aria-hidden size={13} />
              Read in text
            </Link>
            {selectedNode.lean_decls.length > 0 ? (
              <button
                type="button"
                className="btn"
                onClick={() => onOpenLean(selectedNode)}
                disabled={busyLean !== null}
              >
                <Braces aria-hidden size={13} />
                {busyLean === selectedNode.label ? "Opening…" : "Open Lean"}
              </button>
            ) : null}
            <button type="button" className="btn" onClick={() => onFocusId(selectedNode.label)}>
              <Focus aria-hidden size={13} />
              Focus neighborhood
            </button>
            {selectedNode.lean_decls.length > 0 ? (
              <span className="ml-auto max-w-full truncate font-mono text-[0.6875rem] text-ink-muted">
                {selectedNode.lean_decls.join(" · ")}
              </span>
            ) : null}
          </div>
        </div>
      ) : (
        <p className="mt-2 text-[0.6875rem] text-ink-muted">
          Click a node to preview its status and open its Lean source. Drag to pan; scroll to zoom.
        </p>
      )}
    </div>
  );
}
