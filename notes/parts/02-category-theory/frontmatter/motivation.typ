#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Across mathematics the same constructions recur in different disguises: products of sets, groups, topological spaces, and vector spaces; free groups, polynomial rings, and Stone--#("\u{010C}")ech compactifications; kernels, quotients, and pullbacks. Proving basic properties of each construction separately by chasing elements obscures why those properties hold and misses the structural invariants that survive when one passes from one mathematical domain to another.

Part II shifts focus from the internal elements of an object to the morphisms connecting objects of a given kind. Through categories, functors, natural transformations, the Yoneda lemma, limits and colimits, adjunctions, and their formalization in Lean 4, universal properties replace ad hoc elementwise blueprints with characterizations unique up to canonical isomorphism. This language becomes the structural spine for algebra (Part IV), homological algebra (Part V), and sheaves and schemes (Part X).
