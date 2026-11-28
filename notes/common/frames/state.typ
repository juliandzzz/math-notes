// A small wrapper making Typst `state` usable like a React-style hook:
// calling the returned function with no argument reads the state, calling it
// with a location reads the state at that location, and the second tuple
// member updates it.
//
// Vendored from @preview/theorion:0.6.0 for the flat-counter frame machinery;
// see `notes/common/frames/README.md` for why the package is vendored and what
// changed.

#let use-state(key, init) = {
  let used-state = state(key, init)
  return (
    (..args) => {
      let arg = args.pos().at(0, default: none)
      if arg == none {
        used-state.final()
      } else if type(arg) == function {
        used-state.at(arg())
      } else {
        used-state.at(arg)
      }
    },
    value => used-state.update(value),
  )
}

/// Global numbering format for the frames. The book always prints a flat
/// "1"-style number, so this stays at its default; `set-theorion-numbering`
/// exists for callers that want another format.
#let (get-theorion-numbering, set-theorion-numbering) = use-state("theorion-numbering", "1.1")
