// Numbered environment frames for the book.
//
// This is a vendored, performance-oriented build of @preview/theorion:0.6.0.
// The package is vendored rather than patched in place because the change is
// substantial: upstream resolves every environment number by querying all
// headings before it, which is quadratic over a book of this size (see
// `counter.typ`). Everything else --- the frame shape, the numbering format, the
// three typographic styles, the indent repair --- is upstream's, kept so the
// book looks exactly as it did.
//
// Modules:
//   state.typ     React-style `state` wrapper and the global numbering format
//   counter.typ   the flat environment counter (the performance change)
//   display.typ   printing a frame's number at the right location
//   frame.typ     `make-frame`: figure, counter step, renderer wiring
//   render.typ    `render-fn`: the three typographic styles
//   indent.typ    first-line-indent repair inside frames
//   language.typ  direction-aware helpers
//   restate.typ   re-rendering frames with another renderer (unused, kept for API parity)
//
// `template.typ` imports from this file only.

#import "state.typ": get-theorion-numbering, set-theorion-numbering
#import "counter.typ": richer-counter
#import "display.typ": theorion-display-number
#import "frame.typ": make-frame
#import "render.typ": render-fn, statement-lead
#import "indent.typ": indent-repairer, indent-fakepar, get-indent-mode, set-indent-mode
#import "language.typ": language-aware-start
#import "i18n.typ": theorion-i18n, theorion-i18n-map