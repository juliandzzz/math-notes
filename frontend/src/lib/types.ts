/** Wire formats for the Axum API. These mirror the locked shared contracts. */

export type LeanStatus = "verified" | "stated";
export type BlueprintStatus = LeanStatus | "informal";

export interface LeanRefBadge {
  decl: string;
  short_name: string;
  module: string;
  file: string;
  kind: string;
  status: LeanStatus;
  start_line: number;
  end_line: number;
}

export interface PageSummary {
  slug: string;
  title: string;
  division: string;
  chapter_num: number | null;
  label_count: number;
  verified_count: number;
}

export interface PartSummary {
  id: string;
  number: string;
  title: string;
  total_labels: number;
  verified_labels: number;
  stated_labels: number;
  pages: PageSummary[];
}

export interface Manifest {
  title: string;
  subtitle: string;
  build_id: string;
  stats: {
    parts: number;
    pages: number;
    labels: number;
    lean_modules: number;
    lean_decls: number;
    verified_labels: number;
    stated_labels: number;
  };
  preface: PageSummary;
  parts: PartSummary[];
}

export interface Heading {
  id: string;
  text: string;
  level: number;
}

export interface PageLink {
  slug: string;
  title: string;
  part_number: string | null;
}

export interface PagePayload {
  slug: string;
  part_id: string;
  part_number: string;
  part_title: string;
  division: string;
  chapter_num: number | null;
  title: string;
  html: string;
  headings: Heading[];
  prev: PageLink | null;
  next: PageLink | null;
  lean_labels: Record<string, LeanRefBadge[]>;
}

export interface RefPreview {
  label: string;
  slug: string;
  href: string;
  kind: string;
  number: string | null;
  title: string | null;
  preview_html: string;
  lean_refs: LeanRefBadge[];
}

export type SearchHitType = "page" | "env" | "lean";

export interface SearchHit {
  id: string;
  hit_type: SearchHitType;
  kind: string;
  title: string;
  subtitle: string | null;
  snippet: string;
  href: string;
  part_id: string | null;
  part_number: string | null;
  lean_status: LeanStatus | "none";
  lean_decl: string | null;
}

export interface SearchResponse {
  query: string;
  total: number;
  hits: SearchHit[];
}

export interface LeanDecl {
  name: string;
  short_name: string;
  kind: string;
  module: string;
  file: string;
  start_line: number;
  end_line: number;
  status: LeanStatus;
  signature: string;
  doc: string | null;
  book_refs: string[];
  regions: string[];
  source: string;
  tokens: LeanToken[];
  tactic_states: LeanTacticState[];
}

export interface LeanToken {
  line: number;
  col: number;
  end_col: number;
  text: string;
  kind:
    | "keyword"
    | "ident"
    | "const"
    | "tactic"
    | "type"
    | "comment"
    | "string"
    | "number"
    | "operator";
  target_decl: string | null;
  target_url: string | null;
  is_local_module: boolean;
  type_info: string | null;
  doc: string | null;
}

export interface LeanHypothesis {
  names: string[];
  type: string;
  value: string | null;
}

export interface LeanGoal {
  tag: string | null;
  hypotheses: LeanHypothesis[];
  target: string;
}

export interface LeanTacticState {
  line: number;
  col: number;
  end_line: number;
  end_col: number;
  goals_before: LeanGoal[];
  goals_after: LeanGoal[];
}

export interface LeanModuleSummary {
  module: string;
  file: string;
  decl_count: number;
  verified_count: number;
  stated_count: number;
}

export interface LeanTacticsResponse {
  module: string;
  states: LeanTacticState[];
}

export interface LeanModuleData {
  module: string;
  file: string;
  source: string;
  decls: LeanDecl[];
  regions: Record<string, { start_line: number; end_line: number; decls: string[] }>;
}

export interface LeanModulesResponse {
  modules: LeanModuleSummary[];
}

export interface LeanDeclResponse {
  decl: LeanDecl;
  book_targets: RefPreview[];
}

export interface LeanLabelResponse {
  label: string;
  decls: LeanDecl[];
}

export interface LeanRegionResponse {
  file: string;
  region: string;
  start_line: number;
  end_line: number;
  source: string;
  decls: LeanDecl[];
}

export interface BlueprintPart {
  part_id: string;
  part_number: string;
  title: string;
  total: number;
  verified: number;
  stated: number;
  informal: number;
}

export interface BlueprintNode {
  id: string;
  label: string;
  slug: string;
  part_id: string;
  kind: string;
  number: string | null;
  title: string;
  status: BlueprintStatus;
  lean_decls: string[];
}

export interface BlueprintEdge {
  from: string;
  to: string;
}

export interface BlueprintData {
  summary: {
    total: number;
    verified: number;
    stated: number;
    informal: number;
  };
  by_part: BlueprintPart[];
  nodes: BlueprintNode[];
  edges: BlueprintEdge[];
}

export interface Health {
  ok: boolean;
  pages: number;
  labels: number;
  lean_decls: number;
  lean_modules: number;
  build_id: string;
}
