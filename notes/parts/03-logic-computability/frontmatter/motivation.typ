#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Part I established that first-order logic admits a sound and complete proof system, raising Hilbert's boldest question: can a single finite mechanical procedure decide all mathematical truth, or at least axiomatize arithmetic completely and consistently? Answering that question forces mathematics to define what an *algorithm* is, encode syntax inside arithmetic itself, and confront intrinsic limits that no cleverness or extra axioms can erase.

Part III charts those boundaries and turns them into a positive foundation for computation and proof. Beginning with formal arithmetic and G#("\u{00F6}")del's incompleteness theorems, it develops Turing machines, recursive functions, undecidability, and the arithmetic hierarchy, then introduces the lambda calculus and dependent type theory via the Curry--Howard correspondence. Together, these chapters explain both what cannot be computed at all (setting the stage for Part XVI's complexity theory) and how mathematical proofs become checkable programs in Lean 4.
