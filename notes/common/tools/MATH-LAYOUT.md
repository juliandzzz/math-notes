# Math layout standards

This file records the typographic rules every chapter of the book follows, and
the audit that finds violations. It is the single home for the conventions;
chapter files do not restate them.

## 1. Inline and display math

Typst decides between inline and display math from the spaces next to the
delimiters, not from where the line breaks in the source:

- `$x + y$` sets an inline formula that flows with the paragraph.
- `$ x + y $` sets a display equation on its own line, even when the source line
  has prose on both sides.

Both forms occur in this book. A short formula that deserves a line of its own is
usually written as a one-line display; the multi-line form is for formulas that
also need to be broken.

### What belongs in a display

A formula belongs in a display when it is a *statement*, not a noun. Promote it
when any of the following holds.

- It contains a relation: `=`, `<=`, `>=`, `<=>`, `arrow`, `subset`, `in`,
  `approx`, `equiv`. A formula that asserts something is a display.
- It carries stacked limits — `sum_(n=0)^infinity`, `integral_0^1`,
  `union.big_(i in I)`, `prod_(k=1)^n` — and runs to about 30 characters or more.
- It is longer than about 55 characters whatever its shape.

Keep inline the formulas that are nouns inside the sentence:

- a bare operator on a short argument, such as `$sum_i a_i$`, `$integral f dif mu$`,
  `$union.big_i A_i$`, normally under about 25 characters;
- a single symbol carrying an operator, such as `$norm(T)$` or `$sup A$`;
- a formula the sentence needs as part of a phrase, where moving it out would
  turn the sentence into a colon plus an equation.

The test is the reader's, not the character count. Promote when the formula is
what the sentence is *about*; leave it inline when it is a term inside what the
sentence says.

One further rule: a formula that already appeared as a display a few lines above
stays inline the second time. Two displays of the same equation in one paragraph
read as an error.

## 2. A display equation must fit the measure

The text measures are 453.5 pt in A4 print (25 mm margins), 413.9 pt on
iPad (6 mm), and 425.2 pt on mobile (4 mm). Both device pages are 158 mm
wide, but their margins and heights differ. A display outside the text
area interrupts the page edge; outside the physical page it loses glyphs.
`layout_audit.py` checks both bounds from the untrimmed PDF text.

Break the formula instead:

```typst
$
  op("size")(op("mirror")(t))
  &= 1 + op("size")(op("mirror")(r)) + op("size")(op("mirror")(l)) \
  &= 1 + op("size")(r) + op("size")(l) = op("size")(t),
$
```

A break line ends in exactly one backslash. Two backslashes escape each other,
print a literal backslash, and do not break the line; that mistake compiles
cleanly and is visible only in the PDF.

Split at the outermost relation, arrow or additive term. Align continuation
relations with `&`; for a long calculation, prefer one step per line. If a
split is needed only to fit the PDF, use `pdf-math-align` and `pdf-math-break`
from `template.typ` instead: the MathML stays one scrollable display.

## 3. Body text is justified

`notes/common/book/lib.typ` sets justified English body text, restrained
spacing, and first-line indents for all editions. Headings, table cells,
reference entries, and covers have local ragged settings.

## 4. A big operator needs a space before its body

`$sum_k (a_k)` and `$sum_k(a_k)` are different formulas in Typst. In the second
the parentheses attach to the subscript, so the operator renders with the whole
expression crammed underneath it and no summand at all. The file compiles without
a warning and the formula still fits the measure, so no audit catches it; only
reading the rendered page does.

Write a space after a subscripted operator before a parenthesised body, or brace
the subscript:

    sum_k (a_k)      sum_(k) (a_k)      integral_0^1 (f)

The same applies to `prod`, `integral`, `union.big`, `inter.big`, `liminf`,
`limsup`, `sup`, and `inf`.
## 5. Finding violations

Run these checks from the repository root after building the Part you are editing.

```sh
# Displays that overflow the measure, and long ones near the limit.
python3 notes/common/tools/layout_audit.py build/math-notes-part6.pdf

# Inline math in the sources that should become a display equation.
python3 notes/common/tools/inline_math_scan.py notes/parts/06-real-analysis/

# Break markers, and literal backslashes printed into the PDF.
python3 notes/common/tools/check_math_breaks.py build/math-notes-part6.pdf

# Big operators whose subscript swallowed the summand.
python3 notes/common/tools/check_math_subscripts.py notes/parts/06-real-analysis/
```

`layout_audit.py` includes off-page text and reports physical clipping
separately. It uses math fonts to find candidates, so check the page before
changing a formula. The source checkers do not reformat the manuscript.
