import Lean

/-! A capture is atomically replaced. Its compiler diagnostic is recorded in a
successful Lake module trace, which is what makes the capture publishable. -/

namespace LeanExtract

open Lean System

structure CaptureHeader where
  id : String
  sourceHash : UInt64
  summary : Json
  deriving ToJson, FromJson

def captureMarker (id : String) : String := s!"[notes proof browser {id}]"

def capturePath (moduleName : Name) (root : FilePath := ".") : FilePath :=
  root / ".lake/build/proof-browser" / (moduleName.toString ++ ".capture")

def withAtomicFile (path : FilePath) (write : IO.FS.Handle → IO Unit) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  let tmp := path.addExtension s!"{← IO.Process.getPID}.tmp"
  IO.FS.withFile tmp .write write
  IO.FS.rename tmp path

def captureId (sourceHash : UInt64) (summary : Json) (payload : String) : String :=
  s!"v1-{sourceHash}-{hash summary.compress}-{hash payload}"

def writeCapture (path : FilePath) (source : String) (summary payload : Json) : IO String := do
  let payload := payload.compress
  let sourceHash := hash source
  let id := captureId sourceHash summary payload
  let header : CaptureHeader := { id, sourceHash, summary }
  withAtomicFile path fun file => do
    file.putStrLn (toJson header).compress
    file.putStr payload
  return id

end LeanExtract
