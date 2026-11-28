// A flat counter for numbered environments.
//
// This replaces upstream theorion's `richer-counter`. The book numbers every
// environment kind in one flat sequence ("Theorem 12", "Definition 7") and
// never inherits from headings, so the hierarchical machinery upstream
// provides is not needed --- and it is what made the build expensive: upstream
// resolves `counter.at(loc)` by querying every heading before `loc` and
// re-scanning the document for counter updates, so displaying N numbers in a
// 1000-page book costs O(N^2). In the build trace this was 14 s of CPU, with
// `query(selector(heading))` running 28 047 times.
//
// Here the value comes straight from Typst's own counter, so displaying a
// number is a single counter read with no queries at all.
//
// The returned dictionary has the same shape as upstream's, so `make-frame`
// and its callers are unchanged.

/// Create a counter for numbered environments.
///
/// - identifier (str): Unique identifier for the counter; separate identifiers
///   give separate flat sequences.
/// - inherited-levels (int): Must be 0. Present for signature compatibility.
/// - inherited-from (counter): Must be `heading`. Present for compatibility.
/// - zero-fill (bool), leading-zero (bool): Accepted and ignored; the flat
///   numbering in this book never uses them.
/// -> dictionary of counter functions
#let richer-counter(
  identifier: none,
  inherited-levels: 0,
  inherited-from: heading,
  zero-fill: false,
  leading-zero: false,
) = {
  // The flat sequence is the only case the book uses. Failing loudly beats
  // silently printing a wrong number if a future caller asks for inheritance.
  if inherited-levels != 0 or inherited-from != heading {
    panic(
      "frames: environments are numbered in a flat sequence; inherited counters are not implemented (got inherited-levels: "
        + str(inherited-levels) + ", inherited-from: " + repr(inherited-from) + ").",
    )
  }

  let base = counter("frames-counter:" + str(identifier))

  let at(key) = if key == none { base.final() } else { base.at(key) }
  let get() = base.get()
  let final() = base.final()
  let step(..args) = base.step(..args)
  let update(..args) = base.update(..args)
  let display(..args) = {
    let value = base.get()
    if value.len() == 0 {
      return ""
    }
    if args.pos().len() == 0 {
      numbering("1", ..value)
    } else {
      numbering(args.pos().first(), ..value)
    }
  }

  return (
    step: step,
    update: update,
    at: at,
    get: get,
    final: final,
    display: display,
    // Upstream consults these while resolving inherited numbers; a flat counter
    // has no parent, so they report that and ignore their arguments.
    get-inherited-levels: (..args) => 0,
    set-inherited-levels: (value) => none,
    get-inherited-from: (..args) => heading,
    set-inherited-from: (value) => none,
    get-zero-fill: (..args) => zero-fill,
    set-zero-fill: (value) => none,
    get-leading-zero: (..args) => leading-zero,
    set-leading-zero: (value) => none,
    // Upstream returns the location of the last parent-counter update before a
    // key; a flat counter never inherits, so the key itself is the answer.
    last-update-location: (level, before-key) => before-key,
  )
}