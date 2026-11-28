import Tools.BlueprintIndex
import Tools.CaptureStore
import Std.Time.Zoned

/-! Assemble the web proof index from successful Lake builds, or read only the
compiled metadata needed by Blueprint. -/

open Lean Elab Command System

namespace LeanExtract

/-! ## Capture summaries -/

def ModuleSummary.ofJson (j : Json) : Except String ModuleSummary := do
  let moduleName ← j.getObjValAs? String "module"
  let file ← j.getObjValAs? String "file"
  let declCount ← j.getObjValAs? Nat "decl_count"
  let verifiedCount ← j.getObjValAs? Nat "verified_count"
  let statedCount ← j.getObjValAs? Nat "stated_count"
  let tokenCount ← j.getObjValAs? Nat "token_count"
  let tacticStateCount ← j.getObjValAs? Nat "tactic_state_count"
  let declsJ ← (← j.getObjVal? "decls").getArr?
  let decls ← declsJ.mapM fun dj => do
    let name ← dj.getObjValAs? String "name"
    let shortName ← dj.getObjValAs? String "short_name"
    let kind ← dj.getObjValAs? String "kind"
    let status ← dj.getObjValAs? String "status"
    let signature ← dj.getObjValAs? String "signature"
    let startLine ← dj.getObjValAs? Nat "start_line"
    let endLine ← dj.getObjValAs? Nat "end_line"
    let bookRefs ← dj.getObjValAs? (Array String) "book_refs"
    pure { name, shortName, kind, status, signature, startLine, endLine, bookRefs }
  let regionsJ ← (← j.getObjVal? "regions").getArr?
  let regions ← regionsJ.mapM fun rj => do
    let region ← rj.getObjValAs? String "region"
    let startLine ← rj.getObjValAs? Nat "start_line"
    let endLine ← rj.getObjValAs? Nat "end_line"
    let source ← rj.getObjValAs? String "source"
    let decls ← rj.getObjValAs? (Array String) "decls"
    pure { region, startLine, endLine, source, decls }
  let bookJ ← (← j.getObjVal? "book_refs").getArr?
  let bookRefs ← bookJ.mapM fun entry => do
    let label ← entry.getObjValAs? String "label"
    let badgesJ ← (← entry.getObjVal? "badges").getArr?
    let badges ← badgesJ.mapM fun bj => do
      let decl ← bj.getObjValAs? String "decl"
      let shortName ← bj.getObjValAs? String "short_name"
      let moduleName ← bj.getObjValAs? String "module"
      let file ← bj.getObjValAs? String "file"
      let kind ← bj.getObjValAs? String "kind"
      let status ← bj.getObjValAs? String "status"
      let startLine ← bj.getObjValAs? Nat "start_line"
      let endLine ← bj.getObjValAs? Nat "end_line"
      pure { decl, shortName, moduleName, file, kind, status, startLine, endLine }
    pure (label, badges)
  pure { moduleName, file, declCount, verifiedCount, statedCount, tokenCount, tacticStateCount, decls, regions, bookRefs }

/-! ## Module discovery -/

partial def findLeanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut out : Array System.FilePath := #[]
  for e in entries do
    let p := dir / e.fileName
    if ← p.isDir then
      out := out ++ (← findLeanFiles p)
    else if p.extension == some "lean" then
      out := out.push p
  return out

def moduleNameOf (rel : String) : Name :=
  let parts := rel.splitOn "/"
  let parts := match parts with
    | "lean" :: rest => rest
    | _ => parts
  let parts := match parts.reverse with
    | last :: rest => (last.dropEnd 5).toString :: rest
    | [] => []
  parts.reverse.foldl (fun acc p => Name.str acc p) Name.anonymous

def discoverSources : IO (Array (String × Name)) := do
  let paths ← findLeanFiles "lean"
  let proofFiles := paths.filter fun p =>
    let rel := p.toString
    !rel.startsWith "lean/Tools/"
  return (proofFiles.qsort (fun a b => a.toString < b.toString)).map fun p =>
    (p.toString, moduleNameOf p.toString)

/-! ## Index -/

def buildIndexJson (generatedAt : String) (summaries : Array ModuleSummary) : Json := Id.run do
  let mods := summaries.qsort (fun a b => a.moduleName < b.moduleName)
  let mut refMap : Std.HashMap String (Array Badge) := {}
  for m in mods do
    for (label, badges) in m.bookRefs do
      let cur := match refMap.get? label with | some a => a | none => #[]
      refMap := refMap.insert label (cur ++ badges)
  let refPairs := refMap.toList.toArray.qsort (fun a b => a.1 < b.1)
  let mut regionPairs : Array (String × Json) := #[]
  for m in mods do
    for r in m.regions do
      let key := s!"{m.file}#{r.region}"
      regionPairs := regionPairs.push (key, Json.mkObj [
        ("file", toJson m.file),
        ("region", toJson r.region),
        ("start_line", toJson r.startLine),
        ("end_line", toJson r.endLine),
        ("source", toJson r.source),
        ("decls", toJson r.decls)])
  let regionPairsSorted := regionPairs.qsort (fun a b => a.1 < b.1)
  let mut declPairs : Array (String × Json) := #[]
  for m in mods do
    for d in m.decls do
      declPairs := declPairs.push (d.name, toJson m.moduleName)
  let declPairsSorted := declPairs.qsort (fun a b => a.1 < b.1)
  let moduleJsons := mods.map fun m => Json.mkObj [
    ("module", toJson m.moduleName),
    ("file", toJson m.file),
    ("decl_count", toJson m.declCount),
    ("verified_count", toJson m.verifiedCount),
    ("stated_count", toJson m.statedCount),
    ("decls", Json.arr (m.decls.map DeclSummary.toJson))]
  Json.mkObj [
    ("generated_at", toJson generatedAt),
    ("lean_version", toJson Lean.versionString),
    ("modules", Json.arr moduleJsons),
    ("book_refs", Json.mkObj (refPairs.toList.map fun (l, b) => (l, Json.arr (b.map Badge.toJson)))),
    ("regions", Json.mkObj regionPairsSorted.toList),
    ("decl_to_module", Json.mkObj declPairsSorted.toList)]
/-! ## Publication -/

private def writePayload (outDir : FilePath) (moduleName : Name) (id : String)
    (load : IO String) : IO Unit := do
  let name := moduleName.toString
  let path := outDir / "modules" / (name ++ ".json")
  let key := outDir / ".cache" / (name ++ ".key")
  if (← path.pathExists) && (← key.pathExists) then
    if (← IO.FS.readFile key) == id then return
  let contents ← load
  withAtomicFile path (·.putStr contents)
  withAtomicFile key (·.putStr id)

private def traceAttests (trace : FilePath) (id : String) : IO Bool := do
  let parsed := Json.parse (← IO.FS.readFile trace)
  let logs ← IO.ofExcept ((parsed >>= (·.getObjValAs? (Array Json) "log")).mapError
    (fun err => IO.userError s!"{trace}: {err}"))
  return logs.any fun entry =>
    (entry.getObjValAs? String "message").toOption.any (·.endsWith (captureMarker id))

private def publishCapture (outDir : FilePath) (file : String) (moduleName : Name) : IO ModuleSummary := do
  let src ← IO.FS.readFile file
  let path := capturePath moduleName
  let olean ← Lean.findOLean moduleName
  let trace := olean.withExtension "trace"
  let unverified := IO.userError s!"{path}: missing or out-of-date compiler capture; rebuild {moduleName} without restoring its cached artifacts"
  unless ← path.pathExists do throw unverified
  IO.FS.withFile path .read fun input => do
    let header ← IO.ofExcept ((Json.parse (← input.getLine) >>= fromJson?).mapError
      (fun err => IO.userError s!"{path}: {err}"))
    let header : CaptureHeader := header
    unless header.sourceHash == hash src && (← traceAttests trace header.id) do throw unverified
    let summary ← IO.ofExcept ((ModuleSummary.ofJson header.summary).mapError
      (fun err => IO.userError s!"{path}: {err}"))
    writePayload outDir moduleName header.id do
      let payload ← input.getLine
      unless captureId header.sourceHash header.summary payload == header.id do
        throw (IO.userError s!"{path}: corrupt compiler capture payload")
      pure payload
    return summary

/-- WebMeta declares the attribute used by the plugin; loading the plugin to
compile WebMeta itself would create a build cycle. This small support module
has no proof-library imports. -/
private unsafe def publishWebMeta (outDir : FilePath) (file : String) : IO ModuleSummary := do
  let moduleName := `WebMeta
  let src ← IO.FS.readFile file
  let input := Parser.mkInputContext src file
  Lean.enableInitializersExecution
  let (header, parser, parsed) ← Parser.parseHeader input
  let (env, messages) ← Elab.processHeader header {} parsed input (mainModule := moduleName)
  let state ← Elab.IO.processCommands input parser (Command.mkState env messages {})
  if state.commandState.messages.hasErrors then
    for msg in state.commandState.messages.toList do
      if msg.severity == .error then IO.eprintln (← msg.toString)
    throw (IO.userError s!"{file}: could not render WebMeta")
  let (summary, payload) ← renderModule file moduleName src input.fileMap state.commandState.env
    state.commands state.commandState.infoState.trees.toArray
  let bytes := payload.compress
  writePayload outDir moduleName (captureId (hash src) summary.toJson bytes) (pure bytes)
  return summary

private def prune (dir : FilePath) (names : Array Name) (extension : String) : IO Unit := do
  let keep := names.foldl (init := ({} : Std.HashSet String)) fun set n =>
    set.insert (n.toString ++ extension)
  for entry in ← dir.readDir do
    unless keep.contains entry.fileName do
      IO.FS.removeFile (dir / entry.fileName)

private unsafe def publishIndex (out : FilePath) (files : Array (String × Name)) : IO Unit := do
  let start ← IO.monoMsNow
  let summaries ← files.mapM fun (file, name) =>
    if name == `WebMeta then publishWebMeta out file else publishCapture out file name
  let names := files.map (·.2)
  prune (out / "modules") names ".json"
  prune (out / ".cache") names ".key"
  let generatedAt := Std.Time.DateTime.toISO8601String (← Std.Time.DateTime.now)
  let index := buildIndexJson generatedAt summaries
  withAtomicFile (out / "index.json") (·.putStr index.pretty)
  let totalDecls := summaries.foldl (fun a m => a + m.declCount) 0
  let totalTokens := summaries.foldl (fun a m => a + m.tokenCount) 0
  let totalStates := summaries.foldl (fun a m => a + m.tacticStateCount) 0
  let elapsed := ((← IO.monoMsNow) - start).toFloat / 1000.0
  IO.println s!"lean_extract: {summaries.size} modules, {totalDecls} declarations, {totalTokens} tokens, {totalStates} tactic states in {elapsed} s"

private unsafe def publishBlueprint (path : FilePath) (files : Array (String × Name)) : IO Unit := do
  let start ← IO.monoMsNow
  let refs ← compiledBookRefs files
  let json := Json.mkObj [("book_refs", Json.mkObj (refs.toList.map fun (label, badges) =>
    (label, Json.arr (badges.map Badge.toJson))))]
  withAtomicFile path (·.putStr json.compress)
  let elapsed := ((← IO.monoMsNow) - start).toFloat / 1000.0
  IO.println s!"lean_extract: {refs.size} Blueprint labels from {files.size} compiled modules in {elapsed} s"

end LeanExtract

open LeanExtract

unsafe def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  match args with
  | ["--blueprint", path] => publishBlueprint path (← discoverSources)
  | [out] => publishIndex out (← discoverSources)
  | _ =>
    IO.eprintln "usage: lean_extract <output_dir> | --blueprint <output_file>"
    IO.Process.exit 2
