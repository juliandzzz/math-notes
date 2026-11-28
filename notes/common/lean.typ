// Include a named region of a Lean source file in the textbook.
//
// A region is delimited by line comments:
//
//   -- BEGIN: <region>
//   ...Lean declarations...
//   -- END: <region>
//
// The path is resolved against the Typst project root (the workspace root),
// so it must start with `/`. The Lean source remains the single source of
// truth: nothing is copied into the `.typ` files.

#let lean-snippet(path, region, block: true) = {
  assert(type(path) == str, message: "lean-snippet: path must be a string")
  assert(
    path.starts-with("/"),
    message: "lean-snippet: path must start with `/` (workspace-root-relative), got "
      + repr(path),
  )
  assert(type(region) == str, message: "lean-snippet: region must be a string")

  let source = read(path)
  let lines = source.split("\n")
  let begin-marker = "-- BEGIN: " + region
  let end-marker = "-- END: " + region

  let begins = lines
    .enumerate()
    .filter(pair => pair.at(1).trim() == begin-marker)
  let ends = lines.enumerate().filter(pair => pair.at(1).trim() == end-marker)

  let where = path + " (region `" + region + "`)"
  if begins.len() == 0 {
    panic("lean-snippet: missing marker `" + begin-marker + "` in " + where)
  }
  if begins.len() > 1 {
    panic(
      "lean-snippet: ambiguous marker `"
        + begin-marker
        + "` ("
        + str(begins.len())
        + " occurrences) in "
        + where,
    )
  }
  if ends.len() == 0 {
    panic("lean-snippet: missing marker `" + end-marker + "` in " + where)
  }
  if ends.len() > 1 {
    panic(
      "lean-snippet: ambiguous marker `"
        + end-marker
        + "` ("
        + str(ends.len())
        + " occurrences) in "
        + where,
    )
  }

  let start = begins.first().at(0)
  let stop = ends.first().at(0)
  if start >= stop {
    panic(
      "lean-snippet: `"
        + end-marker
        + "` must come after `"
        + begin-marker
        + "` in "
        + where,
    )
  }

  // Marker lines are dropped, so a region nested inside another region
  // (`co1-terms` inside `ch01-terms`) shows only declarations, not the markers
  // delimiting it.
  let shown = lines
    .slice(start + 1, stop)
    .filter(line => {
      let t = line.trim()
      not (t.starts-with("-- BEGIN:") or t.starts-with("-- END:"))
    })
  let code-text = shown.join("\n")

  // The web edition emits the region as plain semantic markup: a wrapper
  // carrying the source path and region (the site builder joins those against
  // build/lean-index/), with a <pre><code> pair inside. The code text is passed
  // as a string, never as markup, so `--`, `->` and the other Lean tokens reach
  // the page verbatim. An inline occurrence emits the bare <code> element.
  //
  // The print edition keeps the code engine (line numbers, the `lean` language
  // tab, a tinted background). The engine keeps blocks breakable, so a long
  // region that does not fit the remaining space at the bottom of a page flows
  // on instead of pushing a large white gap onto that page.
  context {
    if target() == "html" {
      if block {
        html.elem(
          "div",
          attrs: (class: "lean-snippet", "data-lean-path": path, "data-lean-region": region),
        )[
          #html.elem("pre")[#html.elem("code", attrs: (class: "language-lean"), code-text)]
        ]
      } else {
        html.elem("code", attrs: (class: "language-lean"))[#code-text]
      }
    } else {
      let code-body = raw(code-text, lang: "lean", block: block)
      // Displayed code is set at 9pt, not at the 10.5pt of the prose: Fira Code's
      // x-height (0.53em) is far larger than New Computer Modern's (0.45em), so at
      // equal point size the code looks a size larger than the text around it. 9pt
      // matches the body's apparent size and fits ~84 columns, which is where
      // almost every Lean declaration ends. The size is set *around* the extracted
      // code, before the template's code-block rule renders it, so the code, its line
      // numbers and the `lean` tab all inherit the same size.
      if block {
        set text(size: 9pt)
        code-body
      } else {
        code-body
      }
    }
  }
}

// An inline reference to a Lean declaration, for prose that names one.
//
// The print edition shows the body as written. The web edition wraps it in a
// button carrying `data-lean-decl`, which the site builder turns into a link to
// the declaration page in build/lean-index/ (the index supplies the module, the
// status and the book labels). Keeping the declaration name in the markup means
// the reader can follow it even with scripting disabled once the builder has
// resolved the href.
#let lean-ref(decl, body) = {
  assert(type(decl) == str, message: "lean-ref: decl must be a string")
  context {
    if target() == "html" {
      html.elem(
        "button",
        attrs: (type: "button", class: "lean-inline-ref", "data-lean-decl": decl),
      )[#body]
    } else {
      body
    }
  }
}
