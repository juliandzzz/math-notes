// The English vocabulary the book prints.
//
// Bookly ships seven languages as JSON resources and loads one at run time. This
// book is English-only, so the vocabulary is a dictionary: only the words that
// are actually printed are kept, and no file is read during the build.
//
// A caller may extend it at run time, e.g. to rename the contents title:
//
//   states.localization.update(old => old + (toc: [Contents]))

#let en = (
  part: "Part",
  chapter: "Chapter",
  appendix: "Appendix",
  toc: "Table of contents",
)
