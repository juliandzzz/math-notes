module

public import Lean


/-
Copyright: Part I notes.
-/

/-!
# Book references for Lean declarations

The textbook links prose to Lean declarations by *book label* (the label of a
`#lean-snippet` region or a numbered environment).  A declaration can advertise
the labels it belongs to with the lightweight `@[book_ref "…"]` attribute:

```lean
@[book_ref "co2-yoneda"]
theorem yonedaEquiv_yonedaOfElement ...

@[book_ref "cat-def-yoneda", book_ref "co2-yoneda"]
def yonedaOfElement ...
```

The attribute stores `(declaration, label)` pairs in a persistent environment
extension, so the data is available both while elaborating the declaring module
and from the `.olean` of any module that imports it.  `WebMeta` is
deliberately dependency-free (it imports only `Lean`), so tagging a declaration
never pulls in extra mathematics.

Use `WebMeta.bookRefsOf?` to query the labels of a single declaration and
`WebMeta.allBookRefs` for every pair recorded in the current environment.
-/

@[expose] public section

namespace WebMeta

open Lean

/-- A `(declaration, book label)` pair, as recorded by `@[book_ref "…"]`. -/
abbrev BookRefEntry := Name × String

/-- Labels recorded so far, indexed by declaration name, in the order they were
written. -/
abbrev BookRefState := NameMap (Array String)

/-- Record `label` for `decl`, ignoring duplicates. -/
def BookRefState.add (s : BookRefState) (decl : Name) (label : String) : BookRefState :=
  let labels := s.find? decl |>.getD #[]
  if labels.contains label then s else s.insert decl (labels.push label)

/-- The persistent environment extension backing `@[book_ref "…"]`. -/
initialize bookRefExtension : SimplePersistentEnvExtension BookRefEntry BookRefState ←
  registerSimplePersistentEnvExtension {
    name := `WebMeta.bookRefExtension
    addEntryFn := fun s (decl, label) => s.add decl label
    addImportedFn := fun modules =>
      mkStateFromImportedEntries (fun s (decl, label) => s.add decl label) {} modules
  }

/-- The book labels attached to `decl`, in source order, or `#[]` if none. -/
def bookRefsOf? (env : Environment) (decl : Name) : Array String :=
  (bookRefExtension.getState env).find? decl |>.getD #[]

/-- Every `(declaration, label)` pair recorded in `env`, including imported
modules. -/
def allBookRefs (env : Environment) : Array BookRefEntry :=
  (bookRefExtension.getState env).foldl (init := #[]) fun acc decl labels =>
    labels.foldl (init := acc) fun acc label => acc.push (decl, label)

/-- `@[book_ref "label"]` associates a declaration with the textbook label
`label`.  Repeating the attribute on one declaration records every label.

Anonymous `example` commands cannot carry the attribute (there is no
declaration name to attach it to); use a `-- @book_ref: <label>` comment there
instead, which the extractor also understands. -/
syntax (name := book_ref) "book_ref" (ppSpace str)+ : attr

initialize registerBuiltinAttribute {
  ref := `WebMeta.book_ref
  name := `book_ref
  descr := "Associate a declaration with one or more textbook (Typst) labels."
  applicationTime := .afterTypeChecking
  add := fun decl stx _kind => do
    if decl.isAnonymous then return
    unless stx.getKind matches .str _ "book_ref" do
      throwErrorAt stx "Unexpected syntax for `book_ref`: expected `book_ref \"label\"`"
    for arg in stx[1].getArgs do
      let some label := arg.isStrLit?
        | throwErrorAt arg "Expected a string literal book label"
      modifyEnv fun env => PersistentEnvExtension.addEntry bookRefExtension env (decl, label)
}

end WebMeta
