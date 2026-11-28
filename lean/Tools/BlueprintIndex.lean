import Tools.ProofRender

/-! Blueprint badges from compiled declarations. No proof replay or pretty-printing. -/

namespace LeanExtract

open Lean

/-- Parse only the legacy comment-tagged modules. `@[book_ref]` needs no parser. -/
private def parseCommentCommands (env : Environment) (input : Parser.InputContext) :
    IO (Array Syntax) := do
  let (_, start, headerMessages) ← Parser.parseHeader input
  let mut state := start
  let mut commands := #[]
  let mut messages := headerMessages
  repeat
    let (stx, next, msgs) := Parser.parseCommand input { env, options := {} } state messages
    state := next
    messages := msgs
    if Parser.isTerminalCommand stx then break
    commands := commands.push stx
  if messages.hasErrors then
    for msg in messages.toList do
      if msg.severity == .error then IO.eprintln (← msg.toString)
    throw (IO.userError s!"{input.fileName}: cannot parse legacy book_ref comments without elaboration; use @[book_ref] on a named declaration")
  return commands

unsafe def compiledBookRefs (files : Array (String × Name)) :
    IO (Array (String × Array Badge)) := do
  Lean.enableInitializersExecution
  let env ← Lean.importModules (files.map fun (_, module) => { module }) {}
    (loadExts := true) (level := .private)
  let mut groups := #[]
  for (file, module) in files do
    let some idx := env.getModuleIdx? module
      | throw (IO.userError s!"compiled module {module} not found")
    let refs := WebMeta.bookRefExtension.getModuleEntries env idx
    let src ← IO.FS.readFile file
    let hasComments := !(commentBookRefs src).isEmpty
    if refs.isEmpty && !hasComments then continue
    let labels := refs.foldl (init := ({} : WebMeta.BookRefState)) fun s (n, l) => s.add n l
    let lines := (src.splitOn "\n").toArray
    let ranges := Lean.declRangeExt.toPersistentEnvExtension.getModuleEntries env idx (level := .private)
    let decls := namedDecls env module file lines ranges (fun n => labels.find? n |>.getD #[])
    let mut tagged ← (decls.filter fun (_, d) => !d.bookRefs.isEmpty).mapM fun (ci, d) => do
      return { d with status := ← namedDeclStatus env ci d.source }
    if hasComments then
      let input := Parser.mkInputContext src file
      let commands ← parseCommentCommands env input
      let examples := buildExampleDecls src input.fileMap module file lines commands
      tagged := tagged ++ examples.filter (fun d => !d.bookRefs.isEmpty)
      tagged := tagged.qsort (fun a b => ltPos a.startLine a.startCol b.startLine b.startCol)
    groups := groups.push (bookRefMap tagged)
  let refs := groups.foldl (init := ({} : Std.HashMap String (Array Badge))) fun refs entries =>
    entries.foldl (fun acc (label, badges) => acc.insert label ((acc.getD label #[]) ++ badges)) refs
  return refs.toArray.qsort (fun a b => a.1 < b.1)

end LeanExtract
