// First-line-indent repair for frames.
//
// Bookly sets `par(first-line-indent: (amount: .., all: true))`, so the first
// paragraph inside a frame would start with an indent --- but a theorem or
// definition opens a block, and an indented first line there reads as a
// continuation of the previous paragraph. These helpers cancel that indent and
// keep the vertical rhythm of the paragraph that follows.
//
// Vendored from @preview/theorion:0.6.0 unchanged.

#import "state.typ": use-state

#let (get-indent-mode, set-indent-mode) = use-state("frames-indent-mode", auto)

/// The current indent mode.
///


/// Cancel the first-line indent of the first paragraph and restore the
/// following paragraph's spacing.
#let indent-repairer(cont) = {
  let _negative-indent-if-indent-all = context {
    if par.first-line-indent.all {
      h(-par.first-line-indent.amount)
    }
  }

  let _fakepar = block(sticky: true, breakable: false, context {
    let b = par(box())
    b
    v(-measure(b + b).height)
  })

  [#_negative-indent-if-indent-all#cont#_fakepar]
}

/// A zero-height paragraph that preserves the spacing after a frame.
#let indent-fakepar = context {
  if get-indent-mode() == auto {
    let b = par(box())
    b
    v(-measure(b + b).height)
  }
}