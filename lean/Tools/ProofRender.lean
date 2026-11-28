import Lean
import WebMeta

def localRoots : List String := [
  "Foundations", "Categories", "LogicAndComputation", "AlgebraAndRepresentation",
  "TopologyAndHomology", "RealAnalysis", "ComplexHarmonicAnalysis", "DifferentialEquations",
  "DifferentialGeometry", "AlgebraicGeometryAndNumberTheory", "ProbabilityStatistics",
  "DiscreteMathematics", "NumericalAnalysis", "Optimization", "AsymptoticMethods",
  "TheoreticalComputerScience",
]

def isLocalModuleName (s : String) : Bool :=
  localRoots.any (fun r => s == r || s.startsWith (r ++ "."))


/-! Render the textbook’s Lean index and proof-browser payloads from elaborated commands. -/

open Lean Elab Command

namespace LeanExtract

/-! ## String and position helpers -/

def trimStr (s : String) : String := s.trimAscii.toString

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- `true` when `w` occurs in `s` as a whole identifier-like word. -/
def containsWord (s : String) (w : String) : Bool :=
  let rec go : List String → Bool
    | [] => false
    | [_] => false
    | p :: q :: rest =>
      let before := p.toList.getLast?.map (fun c => !isIdentChar c) |>.getD true
      let after := q.toList.head?.map (fun c => !isIdentChar c) |>.getD true
      (before && after) || go (q :: rest)
  go (s.splitOn w)

def shortNameOf (n : Name) : String :=
  match n.components.reverse with
  | c :: _ => c.toString
  | [] => n.toString

def modulePath (n : Name) : String :=
  String.intercalate "/" (n.components.map Name.toString)

def stxText (input : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some p, some q => String.Pos.Raw.extract input p q
  | _, _ => ""

partial def findSyntax? (p : Syntax → Bool) (stx : Syntax) : Option Syntax :=
  if p stx then some stx
  else stx.getArgs.findSome? (findSyntax? p)

def firstParagraph (s : String) : String :=
  let t := trimStr s
  match t.splitOn "\n\n" with
  | p :: _ => trimStr p
  | [] => t

structure Span where
  line : Nat
  col : Nat
  endLine : Nat
  endCol : Nat
  deriving Inhabited, BEq

def Span.key (s : Span) : String := s!"{s.line}:{s.col}:{s.endLine}:{s.endCol}"

def spanOf (fileMap : FileMap) (stx : Syntax) : Option Span := do
  let p ← stx.getPos?
  let q ← stx.getTailPos?
  let p := fileMap.toPosition p
  let q := fileMap.toPosition q
  some { line := p.line, col := p.column, endLine := q.line, endCol := q.column }

def lePos (l₁ c₁ l₂ c₂ : Nat) : Bool := l₁ < l₂ || (l₁ == l₂ && c₁ <= c₂)

def ltPos (l₁ c₁ l₂ c₂ : Nat) : Bool := l₁ < l₂ || (l₁ == l₂ && c₁ < c₂)

def linesSlice (lines : Array String) (startLine endLine : Nat) : String :=
  if startLine == 0 || endLine < startLine then ""
  else
    let s := startLine - 1
    let e := min endLine lines.size
    if e <= s then "" else String.intercalate "\n" (lines.extract s e).toList

def mergeUnique (a b : Array String) : Array String :=
  b.foldl (init := a) fun acc x => if acc.contains x then acc else acc.push x

/-! ## JSON model -/

structure Hypothesis where
  names : Array String
  type : String
  value : Option String
  deriving Inhabited

structure Goal where
  tag : Option String
  hypotheses : Array Hypothesis
  target : String
  deriving Inhabited

structure Token where
  line : Nat
  col : Nat
  endCol : Nat
  text : String
  kind : String
  targetDecl : Option String := none
  targetUrl : Option String := none
  isLocalModule : Bool := false
  typeInfo : Option String := none
  doc : Option String := none
  deriving Inhabited

structure TacticState where
  line : Nat
  col : Nat
  endLine : Nat
  endCol : Nat
  goalsBefore : Array Goal
  goalsAfter : Array Goal
  deriving Inhabited

structure DeclData where
  name : String
  shortName : String
  kind : String
  moduleName : String
  file : String
  startLine : Nat
  startCol : Nat
  endLine : Nat
  endCol : Nat
  status : String
  signature : String
  doc : Option String
  bookRefs : Array String
  source : String
  tokens : Array Token := #[]
  tacticStates : Array TacticState := #[]
  regions : Array String := #[]
  deriving Inhabited

def optStr : Option String → Json
  | some s => Json.str s
  | none => Json.null

def jnat (n : Nat) : Json := Json.num n
def jbool (b : Bool) : Json := Json.bool b
def jstrs (a : Array String) : Json := Json.arr (a.map Json.str)

def Token.toJson (t : Token) : Json :=
  Json.mkObj [
    ("line", jnat t.line),
    ("col", jnat t.col),
    ("end_col", jnat t.endCol),
    ("text", Json.str t.text),
    ("kind", Json.str t.kind),
    ("target_decl", optStr t.targetDecl),
    ("target_url", optStr t.targetUrl),
    ("is_local_module", jbool t.isLocalModule),
    ("type_info", optStr t.typeInfo),
    ("doc", optStr t.doc)
  ]

def Hypothesis.toJson (h : Hypothesis) : Json :=
  Json.mkObj [
    ("names", jstrs h.names),
    ("type", Json.str h.type),
    ("value", optStr h.value)
  ]

def Goal.toJson (g : Goal) : Json :=
  Json.mkObj [
    ("tag", optStr g.tag),
    ("hypotheses", Json.arr (g.hypotheses.map Hypothesis.toJson)),
    ("target", Json.str g.target)
  ]

def TacticState.toJson (s : TacticState) : Json :=
  Json.mkObj [
    ("line", jnat s.line),
    ("col", jnat s.col),
    ("end_line", jnat s.endLine),
    ("end_col", jnat s.endCol),
    ("goals_before", Json.arr (s.goalsBefore.map Goal.toJson)),
    ("goals_after", Json.arr (s.goalsAfter.map Goal.toJson))
  ]

def DeclData.toJson (d : DeclData) : Json :=
  Json.mkObj [
    ("name", Json.str d.name),
    ("short_name", Json.str d.shortName),
    ("kind", Json.str d.kind),
    ("module", Json.str d.moduleName),
    ("file", Json.str d.file),
    ("start_line", jnat d.startLine),
    ("end_line", jnat d.endLine),
    ("status", Json.str d.status),
    ("signature", Json.str d.signature),
    ("doc", optStr d.doc),
    ("book_refs", jstrs d.bookRefs),
    ("regions", jstrs d.regions),
    ("source", Json.str d.source),
    ("tokens", Json.arr (d.tokens.map Token.toJson)),
    ("tactic_states", Json.arr (d.tacticStates.map TacticState.toJson))
  ]

/-- A declaration as listed in `index.json` (no source, tokens or proof states). -/
structure DeclSummary where
  name : String
  shortName : String
  kind : String
  status : String
  signature : String
  startLine : Nat
  endLine : Nat
  bookRefs : Array String
  deriving Inhabited

structure Badge where
  decl : String
  shortName : String
  moduleName : String
  file : String
  kind : String
  status : String
  startLine : Nat
  endLine : Nat
  deriving Inhabited

structure RegionSummary where
  region : String
  startLine : Nat
  endLine : Nat
  source : String
  decls : Array String
  deriving Inhabited

structure ModuleSummary where
  moduleName : String
  file : String
  declCount : Nat
  verifiedCount : Nat
  statedCount : Nat
  tokenCount : Nat
  tacticStateCount : Nat
  decls : Array DeclSummary
  regions : Array RegionSummary
  bookRefs : Array (String × Array Badge)
  deriving Inhabited

def DeclSummary.toJson (d : DeclSummary) : Json :=
  Json.mkObj [
    ("name", Json.str d.name),
    ("short_name", Json.str d.shortName),
    ("kind", Json.str d.kind),
    ("status", Json.str d.status),
    ("start_line", jnat d.startLine),
    ("end_line", jnat d.endLine),
    ("signature", Json.str d.signature),
    ("book_refs", jstrs d.bookRefs)
  ]

def Badge.toJson (b : Badge) : Json :=
  Json.mkObj [
    ("decl", Json.str b.decl),
    ("short_name", Json.str b.shortName),
    ("module", Json.str b.moduleName),
    ("file", Json.str b.file),
    ("kind", Json.str b.kind),
    ("status", Json.str b.status),
    ("start_line", jnat b.startLine),
    ("end_line", jnat b.endLine)
  ]

def RegionSummary.toJson (r : RegionSummary) : Json :=
  Json.mkObj [
    ("region", Json.str r.region),
    ("start_line", jnat r.startLine),
    ("end_line", jnat r.endLine),
    ("source", Json.str r.source),
    ("decls", jstrs r.decls)
  ]

def ModuleSummary.toJson (m : ModuleSummary) : Json :=
  Json.mkObj [
    ("module", Json.str m.moduleName),
    ("file", Json.str m.file),
    ("decl_count", jnat m.declCount),
    ("verified_count", jnat m.verifiedCount),
    ("stated_count", jnat m.statedCount),
    ("token_count", jnat m.tokenCount),
    ("tactic_state_count", jnat m.tacticStateCount),
    ("decls", Json.arr (m.decls.map DeclSummary.toJson)),
    ("regions", Json.arr (m.regions.map RegionSummary.toJson)),
    ("book_refs", Json.arr (m.bookRefs.map fun (label, badges) =>
      Json.mkObj [("label", Json.str label), ("badges", Json.arr (badges.map Badge.toJson))]))
  ]

/-! ## Book labels and URLs -/

def urlFor (env : Environment) (n : Name) : Option String :=
  match env.getModuleIdxFor? n with
  | none => none
  | some idx =>
    match env.header.moduleNames[idx]? with
    | none => none
    | some modName =>
      let s := modName.toString
      if s.startsWith "Mathlib." || s.startsWith "Batteries." || s.startsWith "Init."
          || s.startsWith "Std." then
        some s!"https://leanprover-community.github.io/mathlib4_docs/{modulePath modName}.html#{n}"
      else
        none

/-- Labels written with the `-- @book_ref: <label>` comment fallback. -/
def commentBookRefs (src : String) : Array String :=
  let marker := "-- @book_ref:"
  (src.splitOn "\n").foldl (init := #[]) fun acc line =>
    let t := trimStr line
    if t.startsWith marker then
      let rest := trimStr (t.drop marker.length).toString
      let labels := rest.splitOn "," |>.flatMap (fun part =>
        (part.splitOn " ").filterMap fun w =>
          let w := trimStr w
          if w.isEmpty then none else some w)
      mergeUnique acc labels.toArray
    else acc

/-! ## Goals -/

def buildGoal (ctx : ContextInfo) (mctx : MetavarContext) (id : MVarId) : IO (Option Goal) := do
  let some md := mctx.decls.find? id | return none
  let tag := if md.userName.isAnonymous then none else some md.userName.eraseMacroScopes.toString
  let (hyps, target) ← ctx.runCoreM (((do
      let target ← Lean.instantiateMVars md.type
      let target := (← Meta.ppExpr target).pretty
      let opts ← getOptions
      let lctx := md.lctx.sanitizeNames.run' { options := opts }
      let mut hyps : Array Hypothesis := #[]
      for d in lctx.foldl (fun acc d => acc.push d) #[] do
        if (!Lean.Meta.pp.auxDecls.get opts && d.isAuxDecl)
            || (!Lean.Meta.pp.implementationDetailHyps.get opts && d.isImplementationDetail) then
          pure ()
        else
          let name := d.userName.simpMacroScopes.toString
          match d with
          | .ldecl _ _ _ _ val (nondep := false) _ => do
            let ty ← Lean.instantiateMVars d.type
            let ty := (← Meta.ppExpr ty).pretty
            let v ← Lean.instantiateMVars val
            let v := (← Meta.ppExpr v).pretty
            hyps := hyps.push { names := #[name], type := ty, value := some v }
          | _ => do
            let ty ← Lean.instantiateMVars d.type
            let ty := (← Meta.ppExpr ty).pretty
            match hyps.back? with
            | some last =>
              if last.value.isNone && last.type == ty then
                hyps := hyps.set! (hyps.size - 1) { last with names := last.names.push name }
              else
                hyps := hyps.push { names := #[name], type := ty, value := none }
            | none =>
              hyps := hyps.push { names := #[name], type := ty, value := none }
      pure (hyps, target)) : MetaM (Array Hypothesis × String)).run' { lctx := md.lctx } { mctx := mctx })
  return some { tag := tag, hypotheses := hyps, target := target }

def buildGoals (ctx : ContextInfo) (mctx : MetavarContext) (ids : List MVarId) : IO (Array Goal) := do
  let mut out : Array Goal := #[]
  for id in ids do
    if let some g ← buildGoal ctx mctx id then
      out := out.push g
  return out

def buildTacticState (ctx : ContextInfo) (ti : TacticInfo) (span : Span) : IO TacticState := do
  let goalsBefore ← buildGoals ctx ti.mctxBefore ti.goalsBefore
  let goalsAfter ← buildGoals ctx ti.mctxAfter ti.goalsAfter
  return {
    line := span.line, col := span.col, endLine := span.endLine, endCol := span.endCol,
    goalsBefore, goalsAfter
  }

/-! ## InfoTree traversal -/

structure TacticEntry where
  ctx : ContextInfo
  info : TacticInfo
  span : Span

partial def collectInfo (env : Environment) (input : String) (fileMap : FileMap)
    (docCache : IO.Ref (Std.HashMap Name (Option String)))
    (ctx? : Option ContextInfo) (tree : InfoTree)
    (tokens : Array Token) (tactics : Array TacticEntry) :
    IO (Array Token × Array TacticEntry) := do
  match tree with
  | .hole _ => pure (tokens, tactics)
  | .context c t => collectInfo env input fileMap docCache (c.mergeIntoOuter? ctx?) t tokens tactics
  | .node info children => do
    let mut tokens := tokens
    let mut tactics := tactics
    match ctx? with
    | none => pure ()
    | some ctx =>
      match info with
      | .ofTermInfo ti =>
        match ti.stx with
        | .ident _ raw _ _ =>
          match spanOf fileMap ti.stx with
          | none => pure ()
          | some span =>
            let rawText := raw.toString
            let spanText := stxText input ti.stx
            -- Synthetic identifiers (e.g. notation-generated parser names) can carry
            -- source info spanning a whole command; only keep real, single-token idents.
            if trimStr spanText == rawText && span.line == span.endLine then
              let lead := (spanText.toList.takeWhile (fun c => c.isWhitespace)).length
              let col := span.col + lead
              let endCol := col + rawText.toList.length
              let expr ← ctx.runMetaM ti.lctx (Lean.instantiateMVars ti.expr)
              let target? : Option Name := match expr with
                | .const n _ => some n
                | _ => none
              let typeInfo? ← try
                  let fmt ← ctx.runMetaM ti.lctx do
                    Meta.ppExpr (← Meta.inferType ti.expr)
                  pure (some fmt.pretty)
                catch _ => pure none
              let doc? ← match target? with
                | none => pure none
                | some n =>
                  match (← docCache.get).get? n with
                  | some d => pure d
                  | none => do
                    let d ← Lean.findDocString? env n
                    docCache.modify (fun m => m.insert n d)
                    pure d
              let tok : Token := {
                line := span.line, col, endCol, text := rawText,
                kind := if target?.isSome then "const" else "ident"
                targetDecl := target?.map toString
                targetUrl := target?.bind (urlFor env)
                isLocalModule := target?.any (fun n => isLocalModuleName n.toString)
                typeInfo := typeInfo?
                doc := doc?.map firstParagraph
              }
              tokens := tokens.push tok
        | _ => pure ()
      | .ofTacticInfo ti =>
        match spanOf fileMap ti.stx with
        | none => pure ()
        | some span =>
          tactics := tactics.push { ctx, info := ti, span }
          -- `LeanToken` has no `end_line`: only single-line tactics become tokens.
          if span.line == span.endLine then
            let tok : Token := {
              line := span.line, col := span.col, endCol := span.endCol, text := stxText input ti.stx,
              kind := "tactic", isLocalModule := false
            }
            tokens := tokens.push tok
      | _ => pure ()
    for child in children.toArray do
      let (tokens', tactics') ← collectInfo env input fileMap docCache (info.updateContext? ctx?) child tokens tactics
      tokens := tokens'
      tactics := tactics'
    pure (tokens, tactics)
/-! ## Declarations -/

def hasSorryAxiom (env : Environment) (n : Name) : IO Bool := do
  let axs ← (Lean.collectAxioms (m := CoreM) n).toIO'
    { fileName := "<lean-extract>", fileMap := default } { env := env }
  return axs.any (fun a => a == `sorryAx)

def kindOf (env : Environment) (ci : ConstantInfo) (src : String) : Option String :=
  match ci with
  | .defnInfo v =>
    if Lean.Meta.isInstanceCore env ci.name then some "instance"
    else match v.hints with
      | .abbrev => some "abbrev"
      | _ => some "def"
  | .thmInfo _ =>
    let isLemma := (src.splitOn "\n").any fun line =>
      let t := trimStr line
      t.startsWith "lemma " || t.startsWith "private lemma " || t.startsWith "protected lemma "
    some (if isLemma then "lemma" else "theorem")
  | .inductInfo _ =>
    if Lean.isClass env ci.name then some "class"
    else if Lean.isStructure env ci.name then some "structure"
    else some "inductive"
  | .axiomInfo _ => some "axiom"
  | .opaqueInfo _ => some "opaque"
  | _ => none

def properSubrange (d e : DeclData) : Bool :=
  let startsBefore := lePos e.startLine e.startCol d.startLine d.startCol
  let endsAfter := lePos d.endLine d.endCol e.endLine e.endCol
  let strict := ltPos e.startLine e.startCol d.startLine d.startCol
    || ltPos d.endLine d.endCol e.endLine e.endCol
  startsBefore && endsAfter && strict

/-- The source-level declarations, excluding generated and nested declarations.
    Both the compiler and Blueprint reader feed this the module’s own ranges. -/
def namedDecls (env : Environment) (moduleName : Name) (fileRel : String)
    (lines : Array String) (ranges : Array (Name × DeclarationRanges))
    (bookRefs : Name → Array String) : Array (ConstantInfo × DeclData) := Id.run do
  let mut cands : Array (ConstantInfo × DeclData) := #[]
  for (name, r) in ranges do
    if name.isInternal || name.isAnonymous then continue
    let some ci := env.find? name | continue
    let startLine := r.range.pos.line
    let endLine := r.range.endPos.line
    let src := linesSlice lines startLine endLine
    let some kind := kindOf env ci src | continue
    cands := cands.push (ci, {
      name := name.toString, shortName := shortNameOf name, kind,
      moduleName := moduleName.toString, file := "/" ++ fileRel,
      startLine, startCol := r.range.pos.column, endLine, endCol := r.range.endPos.column,
      status := "", signature := "", doc := none,
      bookRefs := mergeUnique (bookRefs name) (commentBookRefs src), source := src })
  let kept := cands.filter fun (_, d) => !cands.any fun (_, e) => properSubrange d e
  return kept.qsort (fun (_, a) (_, b) => ltPos a.startLine a.startCol b.startLine b.startCol)

def namedDeclStatus (env : Environment) (ci : ConstantInfo) (src : String) : IO String := do
  if containsWord src "sorry" || containsWord src "admit" || (← hasSorryAxiom env ci.name) then
    return "stated"
  return "verified"

def buildNamedDecls (env : Environment) (moduleName : Name) (fileRel : String)
    (lines : Array String) : IO (Array DeclData) := do
  let ranges := env.constants.foldStage2 (fun acc name _ =>
    match Lean.declRangeExt.find? env name with
    | none => acc
    | some r => acc.push (name, r)) #[]
  (namedDecls env moduleName fileRel lines ranges (WebMeta.bookRefsOf? env)).mapM fun (ci, d) => do
    let signature ← Lean.PrettyPrinter.ppExprLegacy env {} {} {} ci.type
    let doc? ← Lean.findDocString? env ci.name
    let status ← namedDeclStatus env ci d.source
    return { d with status, signature := signature.pretty, doc := doc?.map trimStr }

def buildExampleDecls (input : String) (fileMap : FileMap) (moduleName : Name) (fileRel : String)
    (lines : Array String) (commands : Array Syntax) : Array DeclData :=
  commands.foldl (init := #[]) fun acc c =>
    match findSyntax? (fun s => s.getKind matches .str _ "example") c with
    | none => acc
    | some ex =>
      match spanOf fileMap c with
      | none => acc
      | some span =>
        let src := linesSlice lines span.line span.endLine
        let sigText := match findSyntax? (fun s => s.getKind == `Lean.Parser.Term.typeSpec) ex with
          | some ts => if ts.getArgs.size >= 2 then trimStr (stxText input ts[1]) else ""
          | none => ""
        let status := if containsWord src "sorry" || containsWord src "admit" then "stated" else "verified"
        acc.push {
          name := s!"{moduleName}._example_{span.line}_{span.col}"
          shortName := s!"example_{span.line}"
          kind := "example"
          moduleName := moduleName.toString
          file := "/" ++ fileRel
          startLine := span.line, startCol := span.col
          endLine := span.endLine, endCol := span.endCol
          status,
          signature := sigText
          doc := none
          bookRefs := commentBookRefs src
          source := src
        }

/-! ## Tokens, tactics and regions -/

def dedupeTokens (tokens : Array Token) : Array Token := Id.run do
  let mut index : Std.HashMap String Nat := {}
  let mut out : Array Token := #[]
  for t in tokens do
    let key := s!"{t.line}:{t.col}:{t.endCol}"
    match index.get? key with
    | none =>
      index := index.insert key out.size
      out := out.push t
    | some i =>
      let old := out[i]!
      if old.kind == "ident" && t.kind == "const" then
        out := out.set! i t
  out.qsort (fun a b => ltPos a.line a.col b.line b.col)

def dedupeTactics (entries : Array TacticEntry) : Array TacticEntry := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array TacticEntry := #[]
  for e in entries do
    let key := e.span.key
    if !seen.contains key then
      seen := seen.insert key
      out := out.push e
  out.qsort (fun a b => ltPos a.span.line a.span.col b.span.line b.span.col)

def buildTacticStates (entries : Array TacticEntry) : IO (Array TacticState) := do
  let mut out : Array TacticState := #[]
  for e in dedupeTactics entries do
    out := out.push (← buildTacticState e.ctx e.info e.span)
  return out

def parseRegions (lines : Array String) : Array RegionSummary := Id.run do
  let mut out : Array RegionSummary := #[]
  let mut stack : Array (String × Nat) := #[]
  let mut i := 0
  while i < lines.size do
    let lineNo := i + 1
    let t := trimStr lines[i]!
    if t.startsWith "-- BEGIN: " then
      stack := stack.push (trimStr (t.drop "-- BEGIN: ".length).toString, lineNo)
    else if t.startsWith "-- END: " then
      let name := trimStr (t.drop "-- END: ".length).toString
      match stack.back? with
      | some (topName, topLine) =>
        if topName == name then
          let content := (lines.extract topLine (lineNo - 1)).filter fun l =>
            let u := trimStr l
            !(u.startsWith "-- BEGIN:" || u.startsWith "-- END:")
          out := out.push {
            region := name
            startLine := topLine + 1
            endLine := lineNo - 1
            source := String.intercalate "\n" content.toList
            decls := #[]
          }
          stack := stack.extract 0 (stack.size - 1)
      | none => pure ()
    i := i + 1
  out

def declContains (d : DeclData) (line col : Nat) : Bool :=
  lePos d.startLine d.startCol line col && ltPos line col d.endLine d.endCol

def bookRefMap (decls : Array DeclData) : Array (String × Array Badge) := Id.run do
  let mut m : Std.HashMap String (Array Badge) := {}
  for d in decls do
    for label in d.bookRefs do
      let badge : Badge := {
        decl := d.name, shortName := d.shortName, moduleName := d.moduleName, file := d.file,
        kind := d.kind, status := d.status, startLine := d.startLine, endLine := d.endLine
      }
      let cur := match m.get? label with | some a => a | none => #[]
      m := m.insert label (cur.push badge)
  (m.toList.toArray.qsort (fun a b => a.1 < b.1))

/-! ## Rendered module -/

def renderModule (fileRel : String) (moduleName : Name) (src : String) (fileMap : FileMap)
    (env : Environment) (commands : Array Syntax) (trees : Array InfoTree) :
    IO (ModuleSummary × Json) := do
  let lines := (src.splitOn "\n").toArray
  let examples := buildExampleDecls src fileMap moduleName fileRel lines commands
  let named ← buildNamedDecls env moduleName fileRel lines
  let mut decls : Array DeclData := named ++ examples
  decls := decls.qsort (fun a b => ltPos a.startLine a.startCol b.startLine b.startCol)
  let docCache ← IO.mkRef ({} : Std.HashMap Name (Option String))
  let mut tokens : Array Token := #[]
  let mut tactics : Array TacticEntry := #[]
  for tree in trees do
    let (tokens', tactics') ← collectInfo env src fileMap docCache none tree tokens tactics
    tokens := tokens'
    tactics := tactics'
  let allTokens := dedupeTokens tokens
  let states ← buildTacticStates tactics
  let regions := parseRegions lines
  -- A declaration is part of a region when its source overlaps it.  The range of
  -- a declaration starts at its docstring, which may sit before `-- BEGIN:`; the
  -- snippet itself starts at the marker, so containment is too strict here.
  let inRegion (d : DeclData) (r : RegionSummary) : Bool :=
    d.startLine <= r.endLine && d.endLine >= r.startLine
  let allDecls := decls.map fun d =>
    let regionNames := regions.filter (fun r => inRegion d r)
      |>.map (fun r => r.region)
    { d with
      tokens := allTokens.filter (fun t => declContains d t.line t.col)
      tacticStates := states.filter (fun s => declContains d s.line s.col)
      regions := regionNames }
  let regions := regions.map fun r =>
    let names := allDecls.filter (fun d => inRegion d r)
      |>.map (fun d => d.name)
    { r with decls := names }
  let verified := allDecls.filter (fun d => d.status == "verified") |>.size
  let stated := allDecls.filter (fun d => d.status == "stated") |>.size
  let tokenCount := allDecls.foldl (fun a d => a + d.tokens.size) 0
  let stateCount := allDecls.foldl (fun a d => a + d.tacticStates.size) 0
  let summary : ModuleSummary := {
    moduleName := moduleName.toString
    file := "/" ++ fileRel
    declCount := allDecls.size
    verifiedCount := verified
    statedCount := stated
    tokenCount
    tacticStateCount := stateCount
    decls := allDecls.map fun d => {
      name := d.name, shortName := d.shortName, kind := d.kind, status := d.status
      signature := d.signature, startLine := d.startLine, endLine := d.endLine, bookRefs := d.bookRefs }
    regions
    bookRefs := bookRefMap allDecls
  }
  let regionObj := regions.map fun r =>
    (r.region, Json.mkObj [
      ("start_line", toJson r.startLine),
      ("end_line", toJson r.endLine),
      ("decls", toJson r.decls)])
  let moduleJson := Json.mkObj [
    ("module", toJson moduleName.toString),
    ("file", toJson ("/" ++ fileRel)),
    ("source", toJson src),
    ("decls", Json.arr (allDecls.map DeclData.toJson)),
    ("regions", Json.mkObj regionObj.toList)
  ]
  return (summary, moduleJson)

end LeanExtract
