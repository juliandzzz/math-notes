// Cross-curriculum references that remain readable in standalone builds.
//
// When the target is part of the composed document, render a live reference;
// otherwise show the supplied fallback text.
#let part-ref(target, fallback) = context {
  let hits = query(target)
  if hits.len() == 0 { fallback } else {
    let hit = hits.first()
    if hit.func() == heading { ref(target) }
    else if hit.func() == figure {
      if hit.numbering == none { link(target, fallback) } else { ref(target) }
    } else { link(target, fallback) }
  }
}

// Like part-ref, but always show the descriptive fallback text. Use this for
// Extended Notes, whose headings are numbered as chapters inside the Part.
#let note-ref(target, fallback) = context {
  if query(target).len() == 0 { fallback } else { link(target, fallback) }
}
