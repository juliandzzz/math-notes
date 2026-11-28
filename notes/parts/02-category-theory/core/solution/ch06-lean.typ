#import "/notes/common/template.typ": appendix-section, solution, lean-source
#import "/notes/common/lean.typ": lean-snippet

#appendix-section([Chapter 6 --- Category Theory in Lean])

#solution(<co2-exer-lean-axioms>)[
  The one-line proof is `Category.comp_id f`, because `f >> CategoryStruct.id Y = f` *is* that field of
  the `Category` structure. For `CategoryStruct.id X >> f >> CategoryStruct.id Y = f` one uses `Category.id_comp` for the
  identity on the left and `Category.comp_id` for the identity on the right: after
  rewriting it with `Category.id_comp (f >> CategoryStruct.id Y)`, the goal is `f >> CategoryStruct.id Y = f`, which is
  `Category.comp_id f`. No property of the particular category is used, so the same
  proof works for every `C`.

  The Lean term below illustrates the right unit law for the morphism
  `liftTwice.map f`; its target `liftTwice.obj Y` is inferred from the type of
  that morphism. The two-sided statement is proved above for arbitrary `C`.

  #lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-comp")
  #lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-comp")
]

#solution(<co2-exer-lean-functor-law>)[
  The law is the field `Functor.map_comp` of the functor structure, so the proof is the
  projection `liftTwice.map_comp f g`; in tactic style, `rw [Functor.map_comp]` closes
  the goal because the goal *is* that equation. The proof is short because
  functoriality is not something to be discovered about `liftTwice`: it was required
  when the functor was defined, and the structure stores the witness.

  Note that the statement has the composite on the left and the composite of the maps on
  the right, which is the direction of the field. `rw` uses the field left to right; the
  reverse direction is `(liftTwice.map_comp f g).symm`.

  #lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-functor")
  #lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-functor")
]

#solution(<co2-exer-lean-square>)[
  The naturality square of `alpha` at `f : X --> Y` is the equation of morphisms

  `F.map f >> alpha.app Y = alpha.app X >> G.map f`,

  which is the field `alpha.naturality f`. In diagrammatic order the left side is "first
  $F f$, then $alpha_Y$" and the right side is "first $alpha_X$, then $G f$": the two
  ways around the square. The pullback square of the chapter is the same shape, with
  `Limits.pullback.fst f g >> f = Limits.pullback.snd f g >> g`, the theorem
  `Limits.pullback.condition`; there the two ways around the square are the two ways of
  going from the pullback object to the corner $C$.

  The Lean term below is the naturality statement for the natural transformation
  `uliftNatTrans` of the chapter, closed by the naturality field itself.

  #lean-source("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-square")
  #lean-snippet("/lean/Categories/CategoryTheoryInLean.lean", "co2-lean-ex-square")
]
