// The environment renderer.
//
// One function draws every kind of frame; the `style` argument picks the
// typographic register, mirroring LaTeX's `\theoremstyle`:
//
//   "plain"       bold title, italic body   --- theorem, lemma, corollary
//   "definition"  bold title, upright body  --- definition, exercise, key idea
//   "remark"      italic title, upright body --- remark, example, reference note
//
// Vendored from @preview/theorion:0.6.0 `cosmos/simple.typ`. Only `render-fn`
// is kept: the book constructs its own frames in `template.typ`, so the
// package's catalog of ready-made environments is not needed.
//
// The renderer is target-aware. In print it owns the frame typography. In the
// web edition it contributes nothing but the statement itself: the frame show
// rule in `frame.typ` emits a semantic section whose `data-title` and
// `data-number` attributes carry what the print edition sets in type, and the
// site styles the statement from there. The prefix and the full title are still
// computed by `frame.typ` in both editions --- they cost nothing until laid out ---
// so the two editions share exactly one code path into this function.

#import "indent.typ": indent-repairer, indent-fakepar

// A run-in label is inline for prose. For a list or display it becomes a
// separate line, which must stay with the start of the statement.
#let statement-lead(label, body) = {
  let parts = if body.has("children") { body.children } else { (body,) }
  let opening = parts.find(it => it != [ ] and it != [])
  let block-led = opening != none and (
    opening.func() in (list.item, enum.item, terms.item, list, enum, terms)
    or (opening.func() == math.equation and opening.block)
  )
  if block-led {
    block(above: 0pt, below: 0.42em, sticky: true, breakable: false, label)
  } else {
    label + sym.space
  }
}

/// Render function for theorem environments (similar to amsthm)
#let render-fn(
  prefix: none,
  title: "",
  full-title: auto,
  style: "plain",
  inset: (top: .3em, bottom: .3em),
  body,
) = context {
  if target() == "html" {
    body
  } else {
    let label = if full-title == "" {
      []
    } else if style == "remark" {
      statement-lead(emph[#full-title.], body)
    } else {
      statement-lead(strong[#full-title.], body)
    }
    let statement = if style == "plain" { emph(body) } else { body }
    block(width: 100%, inset: inset, indent-repairer(label + statement))
    indent-fakepar
  }
}