// Top-right language badge for code blocks.
//
// In zebraw, this was implemented with `context { v(-measure(lang-tab).height) ... }`,
// triggering a layout measurement pass for every single code block.
//
// Here, we use `place(top + right, dy: -1.48em, ...)` which positions the badge
// flush with the top-right corner of the code block with zero layout overhead
// and zero measurement calls.

#let render-lang-tab(lang, lang-color, radius, it) = {
  let should-show = if type(lang) == bool {
    lang and it.lang != none
  } else if type(lang) == str {
    lang != ""
  } else {
    false
  }

  if should-show {
    let label-text = if type(lang) == str { lang } else { it.lang }
    place(
      top + right,
      dy: -1.48em,
      box(
        fill: lang-color,
        inset: 0.34em,
        outset: (bottom: radius),
        radius: (top: radius),
        text(
          bottom-edge: "bounds",
          label-text,
        ),
      ),
    )
  }
}
