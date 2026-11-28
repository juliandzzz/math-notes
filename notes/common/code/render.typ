#import "tab.typ": render-lang-tab

// Render a raw block element into a breakable, styled code block.
//
// Replaces the heavy zebraw pipeline:
// - Zero `context layout` and zero `measure()` calls (down from O(N) calls).
// - Single-layer 2-column grid instead of 3-layer nested grids.
// - Native row height synchronization handled by Typst's Rust layout engine.
// - Line numbers marked with `pdf.artifact` for clean copying / accessibility.

#let render-code(
  it,
  numbering: true,
  numbering-offset: 0,
  lang: true,
  lang-color: rgb("#effbf9"),
  background-color: luma(247),
  inset: (top: 0.32em, bottom: 0.32em, left: 0.6em, right: 0.6em),
  radius: 0.2em,
  highlight-lines: (),
  highlight-color: rgb("#94e2d5").lighten(70%),
) = {
  let tab = render-lang-tab(lang, lang-color, radius, it)

  if numbering {
    let line-count = it.lines.len()
    let max-line-num = line-count + numbering-offset
    let num-width = if max-line-num < 100 { 2.1em } else { auto }

    let cells = ()
    for (idx, line) in it.lines.enumerate() {
      let line-num = idx + 1 + numbering-offset
      let is-highlighted = highlight-lines.contains(line-num)
      let line-fill = if is-highlighted { highlight-color } else { none }
      let body = if line.text.trim() == "" { [\ ] } else { line.body }

      cells.push(
        pdf.artifact(
          grid.cell(
            fill: line-fill,
            align: right + top,
            inset: inset,
            str(line-num),
          )
        )
      )
      cells.push(
        grid.cell(
          fill: line-fill,
          align: left + top,
          inset: inset,
          body,
        )
      )
    }

    block(
      width: 100%,
      breakable: true,
      fill: background-color,
      radius: radius,
      stroke: none,
      {
        tab
        grid(
          columns: (num-width, 1fr),
          stroke: none,
          ..cells
        )
      }
    )
  } else {
    let cells = ()
    for (idx, line) in it.lines.enumerate() {
      let line-num = idx + 1 + numbering-offset
      let is-highlighted = highlight-lines.contains(line-num)
      let line-fill = if is-highlighted { highlight-color } else { none }
      let body = if line.text.trim() == "" { [\ ] } else { line.body }

      cells.push(
        grid.cell(
          fill: line-fill,
          align: left + top,
          inset: inset,
          body,
        )
      )
    }

    block(
      width: 100%,
      breakable: true,
      fill: background-color,
      radius: radius,
      stroke: none,
      {
        tab
        grid(
          columns: 1fr,
          stroke: none,
          ..cells
        )
      }
    )
  }
}
