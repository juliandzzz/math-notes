import Tools.ProofRender
import Tools.CaptureStore

/-! Capture proof-browser data in the compiler process already building the module. -/

namespace LeanExtract

open Lean Elab Command

private def captureEnabled : CommandElabM Bool := do
  -- Lake’s editor setup loads the plugin, but only the compiler writes captures.
  return Lean.internal.cmdlineSnapshots.get (← getOptions) &&
    isLocalModuleName (← getEnv).mainModule.toString

/-- Lake can build this package from another directory (`lake -d`). Resolve
the capture destination from the compiler’s source path, not its cwd. -/
private def projectRoot (source relative : System.FilePath) : IO System.FilePath := do
  let mut path ← if source.isAbsolute then pure source else pure ((← IO.Process.getCurrentDir) / source)
  for name in relative.components.reverse do
    let some parent := path.parent
      | throw (IO.userError s!"{source}: expected a source path ending in {relative}")
    unless path.fileName == some name do
      throw (IO.userError s!"{source}: expected a source path ending in {relative}")
    path := parent
  return path

private def captureModule (info : StatefulLinter (Array InfoTree) Unit)
    (commands : Array Syntax) : CommandElabM Unit := do
  unless ← captureEnabled do return
  let env ← getEnv
  let moduleName := env.mainModule
  -- The module hook gets the original parser commands, including #guard_msgs
  -- wrappers. Its saved state precedes the terminal command’s stateful hook.
  let previous ← prevLinterStatesTask (← get).prevLinterStates
  let trees := info.prevState previous.get
  let fileMap ← getFileMap
  let fileRel := Lean.modToFilePath "lean" moduleName "lean"
  let root ← projectRoot (← getFileName) fileRel
  let (summary, payload) ← renderModule fileRel.toString moduleName fileMap.source fileMap env
    commands trees
  let id ← writeCapture (capturePath moduleName root) fileMap.source summary.toJson payload
  logInfo (captureMarker id)

initialize
  let info ← registerStatefulLinter (#[] : Array InfoTree) (τ := Unit)
    (post := fun stx trees _ _ _ => do
      if Parser.isTerminalCommand stx || !(← captureEnabled) then return #[]
      return trees ++ (← getInfoState).trees.toArray)
  addModuleLinter { run := captureModule info, name := `proofBrowserCapture }

end LeanExtract
