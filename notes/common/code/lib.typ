#import "render.typ": render-code

// High-performance code block renderer for mathematical & Lean code snippets.
// Replaces the heavy community package `@preview/zebraw:0.6.3`.
//
// API:
//   code-block(...)
//
// Usage:
//   // In template show rule:
//   show raw.where(block: true): code-block.with(
//     numbering: true,
//     lang: true,
//     background-color: luma(247),
//     inset: (top: 0.32em, bottom: 0.32em, left: 0.6em, right: 0.6em),
//     radius: 0.2em,
//   )

#let code-block(
  numbering: true,
  numbering-offset: 0,
  lang: true,
  lang-color: rgb("#effbf9"),
  background-color: luma(247),
  inset: (top: 0.32em, bottom: 0.32em, left: 0.6em, right: 0.6em),
  radius: 0.2em,
  highlight-lines: (),
  highlight-color: rgb("#94e2d5").lighten(70%),
  ..args,
) = {
  let pos = args.pos()
  if pos.len() > 0 {
    let target = pos.first()
    if type(target) == content and target.func() == raw {
      render-code(
        target,
        numbering: numbering,
        numbering-offset: numbering-offset,
        lang: lang,
        lang-color: lang-color,
        background-color: background-color,
        inset: inset,
        radius: radius,
        highlight-lines: highlight-lines,
        highlight-color: highlight-color,
      )
    } else {
      show raw.where(block: true): it => render-code(
        it,
        numbering: numbering,
        numbering-offset: numbering-offset,
        lang: lang,
        lang-color: lang-color,
        background-color: background-color,
        inset: inset,
        radius: radius,
        highlight-lines: highlight-lines,
        highlight-color: highlight-color,
      )
      target
    }
  } else {
    it => render-code(
      it,
      numbering: numbering,
      numbering-offset: numbering-offset,
      lang: lang,
      lang-color: lang-color,
      background-color: background-color,
      inset: inset,
      radius: radius,
      highlight-lines: highlight-lines,
      highlight-color: highlight-color,
    )
  }
}
