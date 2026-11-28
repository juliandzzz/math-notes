// Direction-aware helpers for the renderers.
//
// Typst document text can be RTL; a renderer that places a hanging mark (an
// opening bracket, a counter prefix) must put it on the side the text starts
// from. These helpers return the correct side for the current `text.lang`.

/// Create a dictionary (right/left: value) based on `text.lang`
///
/// - value (str): left value for LTR text, right value for RTL text
/// -> dictionary
#let language-aware-start(value) = {
  if text.lang == "ar" {
    (right: value)
  } else {
    (left: value)
  }
}