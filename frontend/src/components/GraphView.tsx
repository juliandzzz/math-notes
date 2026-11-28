import { Focus, Maximize2, RotateCcw, X, ZoomIn, ZoomOut } from "lucide-react";
import { type PointerEvent, useCallback, useEffect, useId, useMemo, useRef, useState } from "react";
import { buildGraphLayout, type GraphLayout, type PositionedNode } from "../lib/graph";
import type { BlueprintEdge, BlueprintNode } from "../lib/types";
import { clamp, kindLabel } from "../lib/utils";
import { FormattedTitle } from "./FormattedTitle";
import { StatusPill } from "./StatusPill";

interface Transform {
  x: number;
  y: number;
  k: number;
}

interface ViewportSize {
  width: number;
  height: number;
}

const MIN_READABLE_INITIAL_ZOOM = 0.68;
const DEFAULT_VIEWPORT: ViewportSize = { width: 1100, height: 560 };

function fitRectTransform(
  rect: { x: number; y: number; width: number; height: number },
  viewport: ViewportSize,
  minScale: number,
  maxScale: number,
): Transform {
  const pad = 24;
  const availW = Math.max(160, viewport.width - pad * 2);
  const availH = Math.max(140, viewport.height - pad * 2);
  const rawScale = Math.min(availW / Math.max(1, rect.width), availH / Math.max(1, rect.height));
  const k = clamp(rawScale, minScale, maxScale);
  const scaledW = rect.width * k;
  const scaledH = rect.height * k;
  const x =
    scaledW <= viewport.width ? (viewport.width - scaledW) / 2 - rect.x * k : pad - rect.x * k;
  const y =
    scaledH <= viewport.height ? (viewport.height - scaledH) / 2 - rect.y * k : pad - rect.y * k;
  return { x, y, k };
}

function computeDefaultTransform(
  layout: GraphLayout,
  viewport: ViewportSize,
  focusId: string | null,
): Transform {
  const allRect = { x: 0, y: 0, width: layout.width, height: layout.height };
  const pad = 24;
  const fullFitScale = Math.min(
    (viewport.width - pad * 2) / Math.max(1, layout.width),
    (viewport.height - pad * 2) / Math.max(1, layout.height),
  );
  if (focusId) {
    return fitRectTransform(allRect, viewport, 0.45, 1.25);
  }
  if (fullFitScale >= MIN_READABLE_INITIAL_ZOOM || layout.components.length === 0) {
    return fitRectTransform(allRect, viewport, MIN_READABLE_INITIAL_ZOOM, 1.15);
  }
  // Large multi-cluster parts: frame the largest cluster at crisp readable zoom.
  const primary = layout.components[0];
  const paddedPrimary = {
    x: Math.max(0, primary.x - 20),
    y: Math.max(0, primary.y - 20),
    width: primary.width + 40,
    height: primary.height + 40,
  };
  return fitRectTransform(paddedPrimary, viewport, MIN_READABLE_INITIAL_ZOOM, 1.12);
}

export function GraphView({
  nodes,
  edges,
  partId,
  focusId,
  selectedId,
  includeIsolated = false,
  onSelect,
  onFocusNode,
}: {
  nodes: BlueprintNode[];
  edges: BlueprintEdge[];
  partId: string | null;
  focusId: string | null;
  selectedId: string | null;
  includeIsolated?: boolean;
  onSelect: (node: BlueprintNode | null) => void;
  onFocusNode?: (label: string) => void;
}) {
  const shellRef = useRef<HTMLDivElement>(null);
  const svgRef = useRef<SVGSVGElement>(null);
  const drag = useRef<{
    pointerId: number;
    startX: number;
    startY: number;
    origin: Transform;
  } | null>(null);
  const [viewport, setViewport] = useState<ViewportSize>(DEFAULT_VIEWPORT);
  const viewportRef = useRef<ViewportSize>(DEFAULT_VIEWPORT);
  const hasMeasuredRef = useRef(false);
  const [panning, setPanning] = useState(false);
  const [hoveredId, setHoveredId] = useState<string | null>(null);
  const markerId = useId().replaceAll(":", "");

  const layout = useMemo(
    () => buildGraphLayout(nodes, edges, { partId, focusId, includeIsolated }),
    [nodes, edges, partId, focusId, includeIsolated],
  );

  const [transform, setTransform] = useState<Transform>(() =>
    computeDefaultTransform(layout, DEFAULT_VIEWPORT, focusId),
  );

  const minZoom = useMemo(() => {
    const fitAll = Math.min(
      (viewport.width - 48) / Math.max(1, layout.width),
      (viewport.height - 48) / Math.max(1, layout.height),
    );
    return Math.max(0.1, Math.min(0.28, fitAll * 0.85));
  }, [viewport, layout.width, layout.height]);
  useEffect(() => {
    const shell = shellRef.current;
    if (!shell) return;
    const update = () => {
      const rect = shell.getBoundingClientRect();
      if (rect.width < 40 || rect.height < 40) return;
      const next = { width: Math.round(rect.width), height: Math.round(rect.height) };
      viewportRef.current = next;
      setViewport(next);
      if (!hasMeasuredRef.current) {
        hasMeasuredRef.current = true;
        setTransform(computeDefaultTransform(layout, next, focusId));
      }
    };
    update();
    const observer = new ResizeObserver(update);
    observer.observe(shell);
    return () => observer.disconnect();
  }, [layout, focusId]);

  useEffect(() => {
    setHoveredId(null);
    setTransform(computeDefaultTransform(layout, viewportRef.current, focusId));
  }, [partId, focusId, includeIsolated, layout]);

  useEffect(() => {
    const svg = svgRef.current;
    if (!svg) return;
    const onWheel = (event: WheelEvent) => {
      event.preventDefault();
      const matrix = svg.getScreenCTM();
      if (!matrix) return;
      const point = svg.createSVGPoint();
      point.x = event.clientX;
      point.y = event.clientY;
      const local = point.matrixTransform(matrix.inverse());
      setTransform((previous) => {
        const factor = Math.exp(-event.deltaY * 0.0013);
        const k = clamp(previous.k * factor, minZoom, 3.5);
        const worldX = (local.x - previous.x) / previous.k;
        const worldY = (local.y - previous.y) / previous.k;
        return { k, x: local.x - worldX * k, y: local.y - worldY * k };
      });
    };
    svg.addEventListener("wheel", onWheel, { passive: false });
    return () => svg.removeEventListener("wheel", onWheel);
  }, [minZoom]);

  const zoomBy = useCallback(
    (factor: number) => {
      setTransform((previous) => {
        const k = clamp(previous.k * factor, minZoom, 3.5);
        const centerX = viewport.width / 2;
        const centerY = viewport.height / 2;
        const worldX = (centerX - previous.x) / previous.k;
        const worldY = (centerY - previous.y) / previous.k;
        return { k, x: centerX - worldX * k, y: centerY - worldY * k };
      });
    },
    [minZoom, viewport.width, viewport.height],
  );

  const fitAll = useCallback(() => {
    setTransform(
      fitRectTransform(
        { x: 0, y: 0, width: layout.width, height: layout.height },
        viewport,
        minZoom,
        1.2,
      ),
    );
  }, [layout.width, layout.height, minZoom, viewport]);

  const resetView = useCallback(() => {
    setTransform(computeDefaultTransform(layout, viewport, focusId));
  }, [layout, viewport, focusId]);

  const localPoint = (event: PointerEvent<SVGSVGElement>) => {
    const svg = svgRef.current;
    const matrix = svg?.getScreenCTM();
    if (!svg || !matrix) return { x: 0, y: 0 };
    const point = svg.createSVGPoint();
    point.x = event.clientX;
    point.y = event.clientY;
    return point.matrixTransform(matrix.inverse());
  };

  const onPointerDown = (event: PointerEvent<SVGSVGElement>) => {
    if (event.button !== 0) return;
    if (event.target instanceof Element && event.target.closest("[data-graph-node]")) return;
    const point = localPoint(event);
    drag.current = {
      pointerId: event.pointerId,
      startX: point.x,
      startY: point.y,
      origin: transform,
    };
    event.currentTarget.setPointerCapture(event.pointerId);
    setPanning(true);
  };

  const onPointerMove = (event: PointerEvent<SVGSVGElement>) => {
    if (!drag.current || drag.current.pointerId !== event.pointerId) return;
    const point = localPoint(event);
    setTransform({
      ...drag.current.origin,
      x: drag.current.origin.x + (point.x - drag.current.startX),
      y: drag.current.origin.y + (point.y - drag.current.startY),
    });
  };

  const endDrag = (event: PointerEvent<SVGSVGElement>) => {
    if (!drag.current || drag.current.pointerId !== event.pointerId) return;
    drag.current = null;
    setPanning(false);
    if (event.currentTarget.hasPointerCapture(event.pointerId)) {
      event.currentTarget.releasePointerCapture(event.pointerId);
    }
  };

  const activeHighlightId = hoveredId ?? selectedId;
  const connectedNeighbors = useMemo(() => {
    const set = new Set<string>();
    if (!activeHighlightId) return set;
    for (const edge of layout.edges) {
      if (edge.from === activeHighlightId) set.add(edge.to);
      if (edge.to === activeHighlightId) set.add(edge.from);
    }
    return set;
  }, [activeHighlightId, layout.edges]);

  const cardNode: PositionedNode | null = useMemo(() => {
    const target = hoveredId ?? selectedId;
    if (!target) return null;
    return layout.nodes.find((node) => node.label === target) ?? null;
  }, [hoveredId, selectedId, layout.nodes]);

  const showLabels = transform.k >= 0.52 || layout.nodes.length <= 48;

  return (
    <div className="graph-shell" ref={shellRef}>
      <svg
        ref={svgRef}
        className="graph-svg"
        data-panning={panning ? "true" : undefined}
        viewBox={`0 0 ${viewport.width} ${viewport.height}`}
        role="group"
        aria-label="Dependency graph. Drag to pan, use the wheel to zoom, and select a node for details."
        onPointerDown={onPointerDown}
        onPointerMove={onPointerMove}
        onPointerUp={endDrag}
        onPointerCancel={endDrag}
      >
        <defs>
          <marker
            id={markerId}
            viewBox="0 0 8 8"
            refX="7"
            refY="4"
            markerWidth="5"
            markerHeight="5"
            orient="auto-start-reverse"
          >
            <path d="M 0 0 L 8 4 L 0 8 z" fill="context-stroke" />
          </marker>
        </defs>
        <g transform={`translate(${transform.x} ${transform.y}) scale(${transform.k})`}>
          {layout.edges.map((edge, index) => {
            const highlighted =
              activeHighlightId !== null &&
              (edge.from === activeHighlightId || edge.to === activeHighlightId);
            return (
              <path
                key={`${edge.from}-${edge.to}-${index}`}
                d={edge.path}
                className="graph-edge"
                data-highlighted={highlighted ? "true" : undefined}
                markerEnd={`url(#${markerId})`}
              />
            );
          })}
          {layout.nodes.map((node) => {
            const selected = node.label === selectedId;
            const connected = connectedNeighbors.has(node.label);
            const labelVisible =
              selected ||
              connected ||
              node.label === hoveredId ||
              showLabels ||
              node.degree >= 4 ||
              node.label === focusId;
            return (
              <g
                key={node.label}
                className="graph-node"
                data-graph-node
                data-status={node.status}
                data-selected={selected ? "true" : undefined}
                data-connected={connected ? "true" : undefined}
                transform={`translate(${node.x} ${node.y})`}
                role="button"
                tabIndex={0}
                aria-label={`${node.kind} ${node.number ?? ""} ${node.title} (${node.status})`}
                onClick={(event) => {
                  event.stopPropagation();
                  onSelect(node);
                }}
                onPointerDown={(event) => event.stopPropagation()}
                onPointerEnter={() => setHoveredId(node.label)}
                onPointerLeave={() => setHoveredId((prev) => (prev === node.label ? null : prev))}
                onKeyDown={(event) => {
                  if (event.key === "Enter" || event.key === " ") {
                    event.preventDefault();
                    onSelect(node);
                  }
                }}
              >
                <title>{`${node.title} — ${node.status}`}</title>
                <circle className="graph-node-hit" r={node.radius + 8} fill="transparent" />
                <circle className="graph-node-dot" r={node.radius} />
                {labelVisible ? (
                  <text x={node.radius + 6} y={3.5}>
                    {node.title.length > 26 ? `${node.title.slice(0, 24)}…` : node.title}
                  </text>
                ) : null}
              </g>
            );
          })}
        </g>
      </svg>

      <div className="graph-controls" role="toolbar" aria-label="Graph view controls">
        <button
          type="button"
          className="icon-button"
          onClick={() => zoomBy(1.25)}
          aria-label="Zoom in"
          title="Zoom in"
        >
          <ZoomIn aria-hidden size={14} />
        </button>
        <button
          type="button"
          className="icon-button"
          onClick={() => zoomBy(0.8)}
          aria-label="Zoom out"
          title="Zoom out"
        >
          <ZoomOut aria-hidden size={14} />
        </button>
        <button
          type="button"
          className="tool-button"
          onClick={fitAll}
          aria-label="Fit entire graph"
          title="Fit all nodes in view"
        >
          <Maximize2 aria-hidden size={12} />
          Fit all
        </button>
        <button
          type="button"
          className="icon-button"
          onClick={resetView}
          aria-label="Reset view"
          title="Reset view to main cluster"
        >
          <RotateCcw aria-hidden size={14} />
        </button>
      </div>

      {cardNode ? (
        <div
          className="graph-node-card"
          data-pinned={cardNode.label === selectedId && !hoveredId ? "true" : undefined}
          role="status"
          aria-live="polite"
        >
          <div className="flex items-center gap-1.5">
            <StatusPill status={cardNode.status} />
            <span className="text-[0.6875rem] font-semibold tracking-wide text-ink-muted uppercase">
              {kindLabel(cardNode.kind)} {cardNode.number ?? ""}
            </span>
            {cardNode.label === selectedId ? (
              <button
                type="button"
                className="icon-button ml-auto size-5"
                onClick={() => onSelect(null)}
                aria-label="Clear selected node"
                title="Clear selection"
              >
                <X aria-hidden size={11} />
              </button>
            ) : null}
          </div>
          <p className="mt-1 font-serif text-[0.82rem] leading-snug font-semibold text-ink">
            <FormattedTitle text={cardNode.title} />
          </p>
          <div className="mt-1.5 flex flex-wrap items-center gap-2 text-[0.6875rem] text-ink-muted">
            <span className="font-mono">{cardNode.degree} links</span>
            {cardNode.lean_decls.length > 0 ? (
              <span className="font-mono">{cardNode.lean_decls.length} Lean</span>
            ) : null}
            {cardNode.label === selectedId && onFocusNode && focusId !== cardNode.label ? (
              <button
                type="button"
                className="tool-button ml-auto h-5 px-1.5 text-[0.6875rem]"
                onClick={() => onFocusNode(cardNode.label)}
              >
                <Focus aria-hidden size={10} />
                Focus
              </button>
            ) : null}
          </div>
        </div>
      ) : null}

      <div className="graph-legend" role="group" aria-label="Status legend">
        <span>
          <i className="status-dot" data-status="verified" /> Verified
        </span>
        <span>
          <i className="status-dot" data-status="stated" /> Stated
        </span>
        <span>
          <i className="status-dot" data-status="informal" /> Informal
        </span>
        <span className="max-sm:hidden">
          {layout.nodes.length} shown
          {layout.components.length > 1 ? ` · ${layout.components.length} clusters` : ""}
          {layout.isolatedCount > 0 && !includeIsolated && !focusId
            ? ` · ${layout.isolatedCount} standalone hidden`
            : ""}
        </span>
        <span className="font-mono max-sm:hidden">{Math.round(transform.k * 100)}%</span>
      </div>
    </div>
  );
}
