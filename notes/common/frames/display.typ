// Displaying a frame's number.
//
// A frame's `numbering` is a function that reads its counter at a location and
// formats the value. The subtlety upstream handles here is *which* location:
// the figure's own location sits before the counter step in the body, so the
// number printed there would lag by one. The metadata element emitted inside
// the body (right after the step) has the correct value, so the location of
// the first such metadata after the figure is used instead.
//
// Vendored from @preview/theorion:0.6.0 unchanged, except that the doc comment
// now states the invariant the code depends on.

#import "state.typ": get-theorion-numbering

/// Display the numbering of a frame element.
///
/// - el (content): the `figure` whose number should be printed
/// - returns: the formatted number, or `""` for an unnumbered frame
#let theorion-display-number(el) = {
  assert(type(el) == content and el.func() == figure, message: "The element must be a figure.")
  if el.numbering == none {
    return ""
  } else {
    assert(type(el.numbering) == function, message: "The numbering must be a function with get-loc.")
    // Read the counter where it has already been stepped. The frame body emits
    // its metadata as the very first content after the step, so the first
    // <theorion-frame-metadata> after the figure belongs to this frame; later
    // ones come from nested or subsequent frames and are deliberately ignored.
    let get-loc = () => {
      let metadata-els = query(selector(<theorion-frame-metadata>).after(el.location()))
      if metadata-els.len() > 0 {
        metadata-els.first().location()
      } else {
        el.location()
      }
    }
    let res = (el.numbering)(get-loc: get-loc)
    if type(res) == dictionary {
      assert(
        "kind" in res and "value" in res and res.at("kind") == "static",
        message: "The numbering function must return a dictionary with kind 'static'.",
      )
      return res.at("value")
    } else {
      assert(type(res) == function, message: str(type(res)))
      std.numbering(res)
    }
  }
}
