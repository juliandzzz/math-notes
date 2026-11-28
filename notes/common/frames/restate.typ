// Re-rendering existing frames with a different renderer.
//
// Some documents restate a theorem in a different typographic form (for
// instance, collecting every theorem into an appendix). `theorion-restate`
// walks the frames of the document and re-renders the selected ones.
//
// Vendored from @preview/theorion:0.6.0 unchanged. The book does not currently
// use it; it is kept so the module mirrors the upstream API.

#import "frame.typ": *

/// Restate the theorion frame with a custom filter and render function.
///
/// - filter (function): Filter function to select the frames to restate, such as `it => it.identifier == "theorem"`
/// - render (function): Custom rendering function for the frames, such as `it => it.render` or `it => (prefix: none, title: "", full-title: auto, body) => block[#strong[#full-title.]#sym.space#emph(body)]`
#let theorion-restate(filter: it => true, render: it => it.render) = context {
  for el in query(<theorion-frame-metadata>) {
    let figure-el = query(selector(figure).before(el.location())).last()
    let get-loc = () => el.location()
    let it = el.value
    assert(type(it) == dictionary, message: "The metadata must be a dictionary.")
    it.get-loc = get-loc
    it.el = figure-el
    it.label = if figure-el.has("label") { figure-el.label } else { none }
    let filter = if type(filter) == label {
      it => it.label == filter
    } else {
      filter
    }
    if filter(it) {
      let number = if it.numbering == none and it.number == auto {
        none
      } else {
        it.number
      }
      let prefix = (it.get-prefix)(get-loc, number: number, supplement: it.supplement)
      let actual-full-title = if it.full-title != auto {
        it.full-title
      } else {
        (it.get-full-title)(prefix, it.title)
      }
      (render(it))(
        prefix: prefix,
        title: it.title,
        full-title: actual-full-title,
        it.body,
      )
    }
  }
}