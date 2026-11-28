#heading(level: 2, numbering: none, outlined: false)[Number-theory route] <ag-ant-reading-map>

Chapters 9--14 assume the ring, field, module, and finite Galois theory of Part IV
and trace how ideals, valuations, and units in the ring of integers $O_K$ control
the factorization of rational primes:

+ *Number fields and integers* constructs $O_K$ for a finite extension of $QQ$
  and uses the trace pairing to guarantee an integral basis of rank $[K:QQ]$.
+ *Trace, norm, and discriminant* establishes the index-squared discriminant law
  for sublattices of $O_K$ and classifies quadratic rings of integers.
+ *Dedekind domains and ideals* proves $O_K$ is Noetherian, integrally closed,
  and one-dimensional, yielding unique prime-ideal factorization via local DVRs.
+ *Valuations and local fields* translates ideal exponents into normalized
  valuations, passes to local completions, and states Hensel's simple-root lemma.
+ *Prime splitting* connects the degree identity, decomposition and inertia
  groups, unramified Frobenius elements, and Dedekind's polynomial criterion.
+ *Class groups and units* derives finiteness of the class group from Minkowski's
  bound and unit rank from Dirichlet's theorem, separated by $QQ(sqrt(-5))$ and
  $QQ(sqrt(5))$.

For a proof-oriented companion, J. S. Milne's author-hosted *Algebraic Number
Theory* notes are a useful graduate-level reference. Its Chapters 2--5 cover rings
of integers, ideal factorization, class groups, and units; Chapter 7 introduces
valuations and local fields; Chapter 8 develops the global Galois action. The
course's exact theorem/page citations and the provenance record are collected in
`textbook/part10/SOURCES.md`.

Proof status is stated in the prose. A displayed `Proof` is completed in these
notes; a `Proof sketch` gives only the named steps; a citation identifies a result
whose full proof is elsewhere. The Lean supplement checks only the finite
algebraic computations it displays. It does not certify ideal factorization,
Minkowski's theorem, or Dirichlet's unit theorem.