// In PDF each short reference stays together; the bibliography can break between entries.
// In HTML the same source list and label anchors are exported natively.
#let bibliography-entries(body) = context {
  if target() == "paged" {
    let entries(it) = for entry in it.children {
      block(
        width: 100%,
        breakable: false,
        spacing: 0.45em,
        par(first-line-indent: 0em, hanging-indent: 2em, justify: false, entry.body),
      )
    }
    show list: entries
    show enum: entries
    body
  } else {
    body
  }
}
