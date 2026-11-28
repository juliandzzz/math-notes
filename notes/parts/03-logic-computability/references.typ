#import "/notes/common/bibliography.typ": bibliography-entries

= References and provenance <p03-references>

The bracketed identifiers name the sources cited across Part III (Core Chapters 1--6 and Extended Notes 1--4). Part III shares its primary core texts (`MLC`, `LAMR`, and `TPIL`) with Part I, supplemented by the categorical-logic, type-theory, and program-verification works used in the Extended Notes. Provenance records live in `textbook/part03/SOURCES.md` and `textbook/part01/SOURCES.md`.

#bibliography-entries[
  + *[MLC]* Jeremy Avigad, _Mathematical Logic and Computation_, 1st ed. Cambridge: Cambridge University Press, 2023. ISBN 978-1-108-47875-5 (hbk), 978-1-108-77875-6 (ebook). DOI: 10.1017/9781108778756. #link("https://www.cambridge.org/core/books/mathematical-logic-and-computation/300504EAD8410522CE0C27595D2825A2")[Cambridge Core].

  + *[LAMR]* Jeremy Avigad et al., _Logic and Mechanized Reasoning_. Online textbook. #link("https://avigad.github.io/lamr/")[avigad.github.io/lamr].

  + *[TPIL]* Lean 4 Documentation, _Theorem Proving in Lean 4_. Online manual. #link("https://leanprover.github.io/theorem_proving_in_lean4/")[leanprover.github.io/theorem_proving_in_lean4].

  + *[GTL]* Jean-Yves Girard, Paul Taylor, and Yves Lafont, _Proofs and Types_. Cambridge: Cambridge University Press.

  + *[LS]* Joachim Lambek and Philip J. Scott, _Introduction to Higher-Order Categorical Logic_. Cambridge: Cambridge University Press, 1986.

  + *[Lawvere]* F. William Lawvere, "Diagonal arguments and cartesian closed categories," 1969.
]

== Extended Note 4: Programming Language Semantics, Linear Logic, Separation Logic, and Model Checking

#bibliography-entries[
  + *[Plotkin-PCF]* Gordon D. Plotkin, "LCF considered as a programming language". Theoretical Computer Science 5 (1977), 223--255. #link("https://doi.org/10.1016/0304-3975(77)90044-5")[DOI].

  + *[Winskel]* Glynn Winskel, _The Formal Semantics of Programming Languages: An Introduction_. MIT Press, 1993. #link("https://mitpress.mit.edu/9780262231695/the-formal-semantics-of-programming-languages/")[Publisher].

  + *[Girard-LL]* Jean-Yves Girard, "Linear logic". Theoretical Computer Science 50 (1987), 1--101. #link("https://doi.org/10.1016/0304-3975(87)90045-4")[DOI].

  + *[Hoare]* C. A. R. Hoare, "An axiomatic basis for computer programming". Communications of the ACM 12 (1969), 576--580, 583. #link("https://doi.org/10.1145/363235.363259")[DOI].

  + *[Cook]* Stephen A. Cook, "Soundness and Completeness of an Axiom System for Program Verification". SIAM Journal on Computing 7 (1978), 70--90. #link("https://doi.org/10.1137/0207005")[DOI].

  + *[ORY]* Peter W. O'Hearn, John C. Reynolds, and Hongseok Yang, "Local Reasoning about Programs that Alter Data Structures". Computer Science Logic (2001), 1--19. #link("https://doi.org/10.1007/3-540-44802-0_1")[DOI].

  + *[Reynolds-SL]* John C. Reynolds, "Separation logic: A logic for shared mutable data structures". Proceedings of LICS (2002), 55--74. #link("https://doi.org/10.1109/LICS.2002.1029817")[DOI].

  + *[Kozen-Mu]* Dexter Kozen, "Results on the propositional $mu$-calculus". Theoretical Computer Science 27 (1983), 333--354. #link("https://doi.org/10.1016/0304-3975(82)90125-6")[DOI].

  + *[VW]* Moshe Y. Vardi and Pierre Wolper, "An Automata-Theoretic Approach to Automatic Program Verification (Preliminary Report)". Proceedings of LICS (1986), 332--344. #link("https://lics.siglog.org/1986/VardiWolper-AnAutomataTheoretic.html")[LICS archive].

  + *[BK-Model]* Christel Baier and Joost-Pieter Katoen, _Principles of Model Checking_. MIT Press, 2008. #link("https://mitpress.mit.edu/9780262026499/principles-of-model-checking/")[Publisher].
]
