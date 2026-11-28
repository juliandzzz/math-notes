#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Part III's Core chapters establish the classical limits of arithmetic and computability and introduce the simply typed lambda calculus and basic Lean 4 formalization, yet a large conceptual and engineering gap separates those foundations from modern proof assistants and program verification. Expressing dependent specifications requires universes, inductive families, and equality types; understanding why diagonalization, recursion, and Cartesian closed categories share the same mechanism requires categorical logic; and verifying real concurrent or stateful programs requires operational semantics, resource-sensitive logics, and automated model checking.

These four Extended Notes close that gap along both theoretical and practical axes. Notes 1--2 develop dependent type theory in depth alongside the Lean kernel, elaboration, and advanced formalization techniques; Note 3 unifies Cantor, G#("\u{00F6}")del, Tarski, and Kleene through Lawvere's fixed-point theorem and the Curry--Howard--Lambek correspondence; and Note 4 builds programming-language semantics, linear logic, separation logic, and temporal model checking.
