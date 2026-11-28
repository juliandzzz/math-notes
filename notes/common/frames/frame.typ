// Numbered environment frames.
//
// A frame is a Typst `figure` with a custom kind, a counter step, and a
// renderer that prints "Definition 7" or "Theorem 12" in front of the body.
// The book uses this for its numbered environments (definition, theorem,
// proposition, lemma, corollary, example, exercise) and, with
// `numbering: none`, for its unnumbered commentary (remark, key idea,
// reference note).
//
// Vendored from @preview/theorion:0.6.0 `make-frame`. The only behavioral
// change is the counter: it delegates to the flat sequence in `counter.typ`
// instead of upstream's heading-inheriting `richer-counter`. See
// `notes/common/frames/README.md`.

#import "i18n.typ": theorion-i18n
#import "state.typ": get-theorion-numbering
#import "counter.typ": richer-counter
#import "display.typ": theorion-display-number

// Convert a content value to the plain text of its visible characters.
//
// The HTML edition carries an environment's title and number in attributes
// (`data-title`, `data-number`), and attribute values must be strings. Titles are
// authored as markup ("Smooth *manifold*", "With $x^2$"), so the text is walked
// structurally: text elements contribute their characters, spaces contribute a
// space, and wrappers (strong, emph, math attachments) contribute their children.
// Anything with no textual payload --- a label, a metadata element, a rule ---
// contributes nothing.
#let plain-text(value) = {
  if type(value) == str {
    value
  } else if type(value) != content {
    repr(value)
  } else if value.func() == [ ].func() {
    " "
  } else if value.func() == text {
    value.text
  } else {
    let fields = value.fields()
    if "children" in fields {
      fields.children.map(plain-text).join("")
    } else if "body" in fields {
      plain-text(fields.body)
    } else if "text" in fields {
      // Math operators and text runs both expose a `text` field; in math it
      // holds content rather than a string, so recurse instead of returning it.
      plain-text(fields.text)
    } else if fields.len() > 0 {
      fields.pairs().map(pair => plain-text(pair.at(1))).join("")
    } else {
      ""
    }
  }
}

/// Create a theorem environment based on richer-counter
///
/// - identifier (str): Unique identifier for the counter and the kind of the frame
/// - supplement-map (str, dictionary): Label text or dictionary of labels for different languages
/// - counter (counter): Counter to use. Default is none, which creates a new counter based on the identifier
/// - inherited-levels (int): Number of heading levels to inherit from. Default is 0
/// - inherited-from (counter): Counter to inherit from. Default is heading
/// - numbering (str): Numbering format. Default is get-theorion-numbering
/// - render (function): Custom rendering function
/// - wrapper (function): Optional wrapper applied around the flattened frame body
///   in print, e.g. to set a kind in a smaller size. Default is none.
/// -> (counter, render-fn, frame-fn, show-fn)
#let make-frame(
  identifier,
  supplement-map,
  counter: none,
  inherited-levels: 0,
  inherited-from: heading,
  numbering: get-theorion-numbering,
  render: (prefix: none, title: "", full-title: "", body) => block[*#full-title*: #body],
  wrapper: none,
) = {
  let get-numbering = if type(numbering) != function { (..args) => numbering } else { numbering }
  /// Counter for the frame.
  let frame-counter = if counter != none { counter } else {
    richer-counter(
      identifier: identifier,
      inherited-levels: inherited-levels,
      inherited-from: inherited-from,
    )
  }
  let supplement-i18n = theorion-i18n(supplement-map)
  let display-number(get-loc: here, .._args) = (counter: frame-counter, ..args) => context {
    let loc = get-loc()
    // The counter is stepped at the beginning of the frame body, before this location,
    // so the value already reflects the current frame's number.
    let counter-value = if type(counter) == dictionary {
      (counter.at)(loc)
    } else {
      counter.at(loc)
    }
    std.numbering(get-numbering(get-loc()), ..counter-value)
  }

  /// Useful functions for the frame.
  // Helper: check whether a title value is non-empty (works for both str and content)
  let has-nonempty-title(title) = (type(title) == str and title != "") or (type(title) == content and title != [] and title != [#""])
  let get-prefix(get-loc, number: auto, supplement: auto) = {
    let supplement-content = if supplement == auto { supplement-i18n } else { supplement }
    let number-content = if number == none {
      none
    } else if number == auto {
      display-number(get-loc: get-loc)()
    } else if type(number) == array {
      context std.numbering(get-numbering(get-loc()), ..number)
    } else {
      number
    }
    if number-content == none {
      supplement-content
    } else {
      [#supplement-content #number-content]
    }
  }
  let get-full-title(prefix, title) = [#prefix#{
      if has-nonempty-title(title) [ (#title)]
    }]
  // The printed number of a frame in the web edition, as a string.
  //
  // `theorion-display-number` resolves the number through a `context` block,
  // which is exactly right when the result is laid out (print, references) but
  // yields a deferred context value here, where the number has to become an
  // attribute. The counter and its declared format are reachable directly: the
  // frame metadata inside the body records the counter and sits after the step,
  // so reading the counter at that location is the same value the print edition
  // prints. It is a plain function (no `context` wrapper of its own) so that the
  // show rule, which runs in a context, receives the string rather than a
  // deferred context value.
  let frame-number(it) = {
    if it.numbering == none {
      return ""
    }
    let metas = query(selector(<theorion-frame-metadata>).after(it.location()))
    if metas.len() == 0 {
      return ""
    }
    let meta = metas.first()
    let data = meta.value
    if data.number == auto or type(data.number) == array {
      let value = (data.counter.at)(meta.location())
      return std.numbering(get-numbering(meta.location()), ..value)
    }
    // An explicit number (`#theorem(number: 3)`) never touches the counter.
    plain-text(data.number)
  }
  // Web rendering of a frame: the semantic section the site builder consumes.
  //
  // The figure stays the label target, so Typst resolves @ref across documents of
  // the bundle exactly as it does in print and puts the label id on whatever this
  // show rule returns --- the section itself. The caption moves into `data-title`
  // and the number into `data-number` (omitted for unnumbered commentary), which
  // is what the builder needs to print "Theorem 12" in its own chrome; the body
  // is the statement itself, without the print edition's prefix and typographic
  // styling.
  let frame-section(it) = context {
    let number = frame-number(it)
    let title = plain-text(it.caption.body)
    // Every labeled environment exposes its exact Typst label, referenced or not.
    //
    // Print never needs the distinction, but the web edition keys Lean
    // `@[book_ref]` bindings, blueprint nodes and `/read/...#<label>` deep links
    // off the label. Left to the exporter, an unreferenced label gets no id at
    // all, and a label whose characters are not XML-name-safe is rewritten to an
    // opaque `loc-N`; assigning the id here keeps both the ignored label and the
    // exact spelling. Typst reuses this id as the anchor for @ref, so links and
    // ids stay in agreement.
    let label = it.at("label", default: none)
    let label-str = if label == none { "" } else { str(label) }
    html.elem(
      "section",
      attrs: (:
        class: "env env-" + identifier,
        "data-kind": identifier,
        ..if label-str != "" { (id: label-str, "data-label": label-str) } else { (:) },
        // Empty values are omitted rather than written as bare attributes: an
        // unnumbered environment has no number, and commentary without a title
        // has no title, so the builder can treat absence as "nothing to print".
        ..if number != "" { ("data-number": number) } else { (:) },
        ..if title != "" { ("data-title": title) } else { (:) },
      ),
    )[#it.body]
  }
  /// Frame with the counter.
  let frame(
    title: "",
    outlined: true,
    numbering: display-number,
    number: auto,
    supplement: auto,
    full-title: auto,
    get-prefix: get-prefix,
    get-full-title: get-full-title,
    ..args,
    body,
  ) = {
    // Support positional title syntax: #theorem[Title][Body]
    let actual-title = if args.pos().len() > 0 and (title == "" or title == auto) {
      args.pos().first()
    } else {
      title
    }
    // For array numbers, emit counter update BEFORE the figure so that the
    // counter is set to the correct base value before stepping.
    if type(number) == array and number.len() > 0 {
      let target = number.slice(0, -1) + (number.last() - 1,)
      (frame-counter.update)(target)
    }
    figure(
      kind: identifier,
      supplement: if supplement == auto { supplement-i18n } else { supplement },
      caption: actual-title,
      outlined: outlined,
      numbering: if number == auto or type(number) == array {
        numbering
      } else {
        (..fig-args) => (kind: "static", value: number)
      },
      {
        // Step the counter first so that nested child-counter frames (e.g. a corollary
        // placed inside a theorem body) can inherit the correct parent number.
        if numbering != none and (number == auto or type(number) == array) {
          (frame-counter.step)()
        }
        [#metadata((
            identifier: identifier,
            number: number,
            supplement: supplement,
            supplement-map: supplement-map,
            supplement-i18n: supplement-i18n,
            kind: identifier,
            counter: frame-counter,
            title: actual-title,
            full-title: full-title,
            numbering: numbering,
            outlined: outlined,
            get-prefix: get-prefix,
            get-full-title: get-full-title,
            render: render,
            args: args,
            body: body,
          )) <theorion-frame-metadata>]
        let prefix = get-prefix(
          here,
          number: if numbering == none and number == auto {
            none
          } else if type(number) == array {
            auto
          } else {
            number
          },
          supplement: supplement,
        )
        let actual-full-title = if full-title != auto {
          full-title
        } else {
          get-full-title(prefix, actual-title)
        }
        // `render-fn` is target-aware: the web edition keeps the statement body
        // alone, because the number and the title travel in the section
        // attributes (see `frame-section`). Both editions pass the same body.
        render(
          prefix: prefix,
          title: actual-title,
          full-title: actual-full-title,
          ..args.named(),
          body,
        )
      },
    )
  }
  /// Frame without the counter.
  let frame-box = frame.with(
    numbering: none,
  )
  // Custom reference for an environment of this kind: the same rendering in both
  // editions. `link` follows the label into another document of the bundle and
  // resolves the relative href itself.
  let show-ref(it) = {
    let el = it.element
    if el != none and el.func() == figure and el.kind == identifier {
      link(el.location(), {
        if it.supplement == [-] {
          // @label[-]: number only, no supplement
          if el.numbering == none {
            // No numbering: show title instead
            context {
              let title = el.caption.body
              if has-nonempty-title(title) { title } else { el.supplement }
            }
          } else {
            context theorion-display-number(el)
          }
        } else if it.supplement == [!!] {
          // @label[!!]: supplement + number + title
          let supplement = el.supplement
          if supplement != none {
            supplement
          }
          if el.numbering != none {
            " "
            context theorion-display-number(el)
          }
          context {
            let title = el.caption.body
            if has-nonempty-title(title) [ (#title)]
          }
        } else {
          // Default: supplement + number, or supplement + (title) when unnumbered
          let supplement = if it.supplement == auto { el.supplement } else { it.supplement }
          if el.numbering == none {
            // No numbering: show "Supplement (Title)" or just "Supplement"
            if supplement != none {
              supplement
            }
            context {
              let title = el.caption.body
              if has-nonempty-title(title) [ (#title)]
            }
          } else {
            if supplement != none {
              supplement
              " "
            }
            context theorion-display-number(el)
          }
        }
      })
    } else {
      it
    }
  }

  /// Show rule for the frame.
  let show-frame(body) = context {
    // A show rule only reaches content in its own block, so each branch installs
    // its figure rule and then renders `body` itself.
    if target() == "html" {
      show figure.where(kind: identifier): frame-section
      show ref: show-ref
      body
    } else {
      // Print: drop the figure wrapper and paint the frame with the renderer.
      // A kind that needs typography around the flattened body (the web edition
      // already applies the same wrapper inside the frame) supplies `wrapper`.
      show figure.where(kind: identifier): set align(start)
      show figure.where(kind: identifier): set block(breakable: true)
      show figure.where(kind: identifier): it => if wrapper == none { it.body } else { wrapper(it.body) }
      // Custom outline for the theorem environment.
      show outline: it => {
        show outline.entry: entry => {
          let el = entry.element
          if el.func() == figure and el.kind == identifier {
            block(link(el.location(), entry.indented(
              [#el.supplement #context theorion-display-number(el)],
              {
                entry.body()
                box(width: 1fr, inset: (x: .25em), entry.fill)
                entry.page()
              },
              gap: .5em,
            )))
          } else {
            entry
          }
        }
        it
      }
      show ref: show-ref
      body
    }
  }
  return (frame-counter, frame-box, frame, show-frame)
}