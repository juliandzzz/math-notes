import type { BlueprintEdge, BlueprintNode } from "./types";

export interface PositionedNode extends BlueprintNode {
  x: number;
  y: number;
  radius: number;
  degree: number;
  depth: number;
  componentIndex: number;
}

export interface PositionedEdge extends BlueprintEdge {
  path: string;
  highlighted: boolean;
}

export interface GraphComponentBounds {
  index: number;
  count: number;
  x: number;
  y: number;
  width: number;
  height: number;
}

export interface GraphLayout {
  nodes: PositionedNode[];
  edges: PositionedEdge[];
  components: GraphComponentBounds[];
  width: number;
  height: number;
  totalPartNodes: number;
  connectedCount: number;
  isolatedCount: number;
}

const X_GAP = 236;
const Y_GAP = 40;
const LABEL_RIGHT_PAD = 192;
const PADDING = 48;
const COMP_GAP_X = 64;
const COMP_GAP_Y = 54;
const NEIGHBORHOOD_DEPTH = 2;

function buildUndirectedAdjacency(edges: BlueprintEdge[]): Map<string, Set<string>> {
  const adjacency = new Map<string, Set<string>>();
  const add = (from: string, to: string) => {
    const bucket = adjacency.get(from);
    if (bucket) bucket.add(to);
    else adjacency.set(from, new Set([to]));
  };
  for (const edge of edges) {
    add(edge.from, edge.to);
    add(edge.to, edge.from);
  }
  return adjacency;
}

interface LocalComponentLayout {
  comp: BlueprintNode[];
  width: number;
  height: number;
  localNodes: Array<{ node: BlueprintNode; lx: number; ly: number; depth: number }>;
}

function layoutComponent(
  comp: BlueprintNode[],
  partEdges: BlueprintEdge[],
  adjacency: Map<string, Set<string>>,
  degree: Map<string, number>,
  orderIndex: Map<string, number>,
): LocalComponentLayout {
  const compSet = new Set(comp.map((node) => node.label));
  const inDegree = new Map<string, number>();
  const outNeighbors = new Map<string, string[]>();
  for (const node of comp) {
    inDegree.set(node.label, 0);
    outNeighbors.set(node.label, []);
  }
  for (const edge of partEdges) {
    if (!compSet.has(edge.from) || !compSet.has(edge.to) || edge.from === edge.to) continue;
    inDegree.set(edge.to, (inDegree.get(edge.to) ?? 0) + 1);
    outNeighbors.get(edge.from)?.push(edge.to);
  }

  const depth = new Map<string, number>();
  const queue: string[] = [];
  for (const node of comp) {
    if ((inDegree.get(node.label) ?? 0) === 0) {
      depth.set(node.label, 0);
      queue.push(node.label);
    }
  }

  for (let head = 0; head < queue.length; head += 1) {
    const id = queue[head];
    const d = depth.get(id) ?? 0;
    for (const next of outNeighbors.get(id) ?? []) {
      const candidate = d + 1;
      if ((depth.get(next) ?? 0) < candidate) {
        depth.set(next, candidate);
      }
      const remaining = (inDegree.get(next) ?? 0) - 1;
      inDegree.set(next, remaining);
      if (remaining === 0) queue.push(next);
    }
  }

  // Handle cyclic nodes that Kahn's pass did not finalize.
  const remainingNodes = comp
    .filter((node) => !depth.has(node.label))
    .sort(
      (a, b) =>
        (inDegree.get(a.label) ?? 0) - (inDegree.get(b.label) ?? 0) ||
        (degree.get(b.label) ?? 0) - (degree.get(a.label) ?? 0),
    );
  for (const seed of remainingNodes) {
    if (depth.has(seed.label)) continue;
    let seedDepth = 0;
    for (const neighbor of adjacency.get(seed.label) ?? []) {
      const nd = depth.get(neighbor);
      if (nd !== undefined) seedDepth = Math.max(seedDepth, nd + 1);
    }
    depth.set(seed.label, seedDepth);
    const bfs = [seed.label];
    for (let head = 0; head < bfs.length; head += 1) {
      const id = bfs[head];
      const d = depth.get(id) ?? 0;
      for (const neighbor of adjacency.get(id) ?? []) {
        if (!compSet.has(neighbor) || depth.has(neighbor)) continue;
        depth.set(neighbor, d + 1);
        bfs.push(neighbor);
      }
    }
  }

  let maxDepth = 0;
  for (const d of depth.values()) maxDepth = Math.max(maxDepth, d);
  const layers: BlueprintNode[][] = Array.from({ length: maxDepth + 1 }, () => []);
  for (const node of comp) {
    layers[depth.get(node.label) ?? 0].push(node);
  }

  // Initial ordering in each layer.
  layers.forEach((layer) => {
    layer.sort(
      (a, b) =>
        (degree.get(b.label) ?? 0) - (degree.get(a.label) ?? 0) ||
        (orderIndex.get(a.label) ?? 0) - (orderIndex.get(b.label) ?? 0),
    );
  });

  // Two-pass barycenter sweep to minimize edge crossings.
  const rankInLayer = new Map<string, number>();
  const refreshRanks = () => {
    for (const layer of layers) {
      layer.forEach((node, idx) => {
        rankInLayer.set(node.label, idx);
      });
    }
  };
  refreshRanks();

  for (let pass = 0; pass < 2; pass += 1) {
    for (let l = 1; l < layers.length; l += 1) {
      layers[l].sort((a, b) => {
        const score = (node: BlueprintNode) => {
          let sum = 0;
          let cnt = 0;
          for (const nb of adjacency.get(node.label) ?? []) {
            if ((depth.get(nb) ?? 0) < l) {
              sum += rankInLayer.get(nb) ?? 0;
              cnt += 1;
            }
          }
          return cnt > 0 ? sum / cnt : (rankInLayer.get(node.label) ?? 0);
        };
        return score(a) - score(b);
      });
      refreshRanks();
    }
    for (let l = layers.length - 2; l >= 0; l -= 1) {
      layers[l].sort((a, b) => {
        const score = (node: BlueprintNode) => {
          let sum = 0;
          let cnt = 0;
          for (const nb of adjacency.get(node.label) ?? []) {
            if ((depth.get(nb) ?? 0) > l) {
              sum += rankInLayer.get(nb) ?? 0;
              cnt += 1;
            }
          }
          return cnt > 0 ? sum / cnt : (rankInLayer.get(node.label) ?? 0);
        };
        return score(a) - score(b);
      });
      refreshRanks();
    }
  }

  const maxLayerLen = Math.max(1, ...layers.map((layer) => layer.length));
  const compHeight = Math.max(44, (maxLayerLen - 1) * Y_GAP + 32);
  const compWidth = Math.max(240, (layers.length - 1) * X_GAP + LABEL_RIGHT_PAD + 20);
  const centerY = compHeight / 2;

  const localNodes: Array<{ node: BlueprintNode; lx: number; ly: number; depth: number }> = [];
  layers.forEach((layer, layerIndex) => {
    const layerSpan = (layer.length - 1) * Y_GAP;
    const startY = centerY - layerSpan / 2;
    const lx = 16 + layerIndex * X_GAP;
    layer.forEach((node, nodeIndex) => {
      localNodes.push({
        node,
        lx,
        ly: startY + nodeIndex * Y_GAP,
        depth: layerIndex,
      });
    });
  });

  return { comp, width: compWidth, height: compHeight, localNodes };
}

export function buildGraphLayout(
  nodes: BlueprintNode[],
  edges: BlueprintEdge[],
  options: { partId: string | null; focusId: string | null; includeIsolated?: boolean },
): GraphLayout {
  const partNodes = options.partId
    ? nodes.filter((node) => node.part_id === options.partId)
    : nodes;
  const orderIndex = new Map(partNodes.map((node, idx) => [node.label, idx]));
  const byId = new Map(partNodes.map((node) => [node.label, node]));
  const partEdges = edges.filter((edge) => byId.has(edge.from) && byId.has(edge.to));
  const adjacency = buildUndirectedAdjacency(partEdges);

  const degree = new Map<string, number>();
  for (const node of partNodes) {
    degree.set(node.label, adjacency.get(node.label)?.size ?? 0);
  }

  const connectedNodes = partNodes.filter((node) => (degree.get(node.label) ?? 0) > 0);
  const isolatedAll = partNodes.filter((node) => (degree.get(node.label) ?? 0) === 0);

  let included = new Set<string>();
  const focus = options.focusId && byId.has(options.focusId) ? options.focusId : null;

  if (focus) {
    included.add(focus);
    let frontier = [focus];
    for (let depth = 0; depth < NEIGHBORHOOD_DEPTH; depth += 1) {
      const next: string[] = [];
      for (const id of frontier) {
        for (const neighbor of adjacency.get(id) ?? []) {
          if (included.has(neighbor)) continue;
          included.add(neighbor);
          next.push(neighbor);
        }
      }
      frontier = next;
      if (frontier.length === 0) break;
    }
  } else if (options.includeIsolated || connectedNodes.length === 0) {
    included = new Set(partNodes.map((node) => node.label));
  } else {
    included = new Set(connectedNodes.map((node) => node.label));
  }

  const selectedNodes = partNodes.filter((node) => included.has(node.label));
  const selectedConnected = selectedNodes.filter((node) => (degree.get(node.label) ?? 0) > 0);
  const selectedIsolated = selectedNodes.filter((node) => (degree.get(node.label) ?? 0) === 0);

  // Partition connected subgraph into components sorted largest-first.
  const visitedComp = new Set<string>();
  const rawComponents: BlueprintNode[][] = [];
  for (const node of selectedConnected) {
    if (visitedComp.has(node.label)) continue;
    const comp: BlueprintNode[] = [];
    const q = [node.label];
    visitedComp.add(node.label);
    for (let head = 0; head < q.length; head += 1) {
      const id = q[head];
      const item = byId.get(id);
      if (item) comp.push(item);
      for (const neighbor of adjacency.get(id) ?? []) {
        if (!included.has(neighbor) || visitedComp.has(neighbor)) continue;
        visitedComp.add(neighbor);
        q.push(neighbor);
      }
    }
    rawComponents.push(comp);
  }
  rawComponents.sort((a, b) => {
    if (focus) {
      const aFocus = a.some((n) => n.label === focus) ? 1 : 0;
      const bFocus = b.some((n) => n.label === focus) ? 1 : 0;
      if (aFocus !== bFocus) return bFocus - aFocus;
    }
    return b.length - a.length;
  });

  const localLayouts = rawComponents.map((comp) =>
    layoutComponent(comp, partEdges, adjacency, degree, orderIndex),
  );

  const totalArea = localLayouts.reduce((sum, c) => sum + c.width * c.height, 0);
  const maxCompW = localLayouts.reduce((mx, c) => Math.max(mx, c.width), 420);
  const targetRowWidth =
    localLayouts.length <= 1
      ? maxCompW
      : Math.max(maxCompW, Math.min(3400, Math.max(2450, Math.round(Math.sqrt(totalArea * 2.5)))));

  // Shelf + sub-column 2D packing: largest component sits top-left, smaller clusters
  // fill remaining column heights or wrap onto balanced horizontal rows.
  const positions = new Map<string, PositionedNode>();
  const componentBounds: GraphComponentBounds[] = [];

  interface ShelfColumn {
    x: number;
    width: number;
    nextY: number;
  }

  let shelfY = PADDING;
  let shelfHeight = 0;
  let cursorX = PADDING;
  let shelfCols: ShelfColumn[] = [];
  let maxRightX = PADDING + 420;
  let maxBottomY = PADDING;

  localLayouts.forEach((layout, compIdx) => {
    let placedX = 0;
    let placedY = 0;

    const reusableCol = shelfCols.find(
      (col) => col.width >= layout.width && col.nextY - shelfY + layout.height <= shelfHeight,
    );

    if (reusableCol) {
      placedX = reusableCol.x;
      placedY = reusableCol.nextY;
      reusableCol.nextY += layout.height + COMP_GAP_Y;
    } else if (shelfCols.length === 0 || cursorX - PADDING + layout.width <= targetRowWidth) {
      placedX = cursorX;
      placedY = shelfY;
      shelfCols.push({
        x: placedX,
        width: layout.width,
        nextY: shelfY + layout.height + COMP_GAP_Y,
      });
      cursorX += layout.width + COMP_GAP_X;
      shelfHeight = Math.max(shelfHeight, layout.height);
    } else {
      shelfY += shelfHeight + COMP_GAP_Y;
      shelfHeight = layout.height;
      placedX = PADDING;
      placedY = shelfY;
      shelfCols = [{ x: placedX, width: layout.width, nextY: shelfY + layout.height + COMP_GAP_Y }];
      cursorX = PADDING + layout.width + COMP_GAP_X;
    }

    maxRightX = Math.max(maxRightX, placedX + layout.width);
    maxBottomY = Math.max(maxBottomY, placedY + layout.height);
    componentBounds.push({
      index: compIdx,
      count: layout.comp.length,
      x: placedX,
      y: placedY,
      width: layout.width,
      height: layout.height,
    });

    for (const item of layout.localNodes) {
      const deg = degree.get(item.node.label) ?? 0;
      positions.set(item.node.label, {
        ...item.node,
        x: placedX + item.lx,
        y: placedY + item.ly,
        radius: 5.5 + Math.min(8, Math.sqrt(deg) * 2.1),
        degree: deg,
        depth: item.depth,
        componentIndex: compIdx,
      });
    }
  });

  // Pack standalone nodes in a compact grid below connected clusters.
  if (selectedIsolated.length > 0) {
    const startY = localLayouts.length > 0 ? maxBottomY + COMP_GAP_Y : PADDING;
    const cols = Math.max(4, Math.min(10, Math.floor((targetRowWidth - PADDING) / 220) || 6));
    const colGap = 224;
    const rowGap = 36;
    selectedIsolated.forEach((node, index) => {
      const col = index % cols;
      const row = Math.floor(index / cols);
      const x = PADDING + 16 + col * colGap;
      const y = startY + row * rowGap;
      maxRightX = Math.max(maxRightX, x + LABEL_RIGHT_PAD);
      maxBottomY = Math.max(maxBottomY, y + 24);
      positions.set(node.label, {
        ...node,
        x,
        y,
        radius: 5,
        degree: 0,
        depth: 0,
        componentIndex: -1,
      });
    });
  }

  const height = Math.max(360, maxBottomY + PADDING);
  const width = Math.max(520, maxRightX + PADDING);

  const edgePaths = partEdges
    .filter((edge) => included.has(edge.from) && included.has(edge.to))
    .map<PositionedEdge>((edge) => {
      const from = positions.get(edge.from);
      const to = positions.get(edge.to);
      if (!from || !to) return { ...edge, path: "", highlighted: false };
      const dx = to.x - from.x;
      const dy = to.y - from.y;
      const length = Math.hypot(dx, dy) || 1;
      const offsetFrom = from.radius + 3;
      const offsetTo = to.radius + 6;
      const sx = from.x + (dx / length) * offsetFrom;
      const sy = from.y + (dy / length) * offsetFrom;
      const tx = to.x - (dx / length) * offsetTo;
      const ty = to.y - (dy / length) * offsetTo;
      let path: string;
      if (dx > 8) {
        path = `M ${sx} ${sy} C ${sx + dx * 0.42} ${sy}, ${tx - dx * 0.42} ${ty}, ${tx} ${ty}`;
      } else if (Math.abs(dx) <= 8) {
        const curve = 48;
        path = `M ${sx} ${sy} C ${sx + curve} ${sy}, ${tx + curve} ${ty}, ${tx} ${ty}`;
      } else {
        const arc = 42 + Math.min(90, Math.abs(dx) * 0.16);
        path = `M ${sx} ${sy} C ${sx} ${sy + arc}, ${tx} ${ty + arc}, ${tx} ${ty}`;
      }
      return {
        ...edge,
        path,
        highlighted: false,
      };
    });

  return {
    nodes: selectedNodes
      .map((node) => positions.get(node.label))
      .filter((node): node is PositionedNode => Boolean(node)),
    edges: edgePaths,
    components: componentBounds,
    width,
    height,
    totalPartNodes: partNodes.length,
    connectedCount: connectedNodes.length,
    isolatedCount: isolatedAll.length,
  };
}
