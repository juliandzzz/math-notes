#import "/notes/common/tables.typ": data-table

#heading(level: 2, numbering: none, outlined: false)[Cardinals and ordinals]

The symbol $|A|$ is shared notation for the cardinality of $A$; the entries
below are used specifically in Extended Note 2.

#set text(size: 10pt)
#data-table(
  (
    ([`#A`], [Lean's notation for the cardinality of $A$]),
    ([$aleph_0$, $aleph_1$], [the first infinite cardinal and the first uncountable cardinal]),
    ([$frak(c)$], [the cardinality of the continuum, $2^(aleph_0)$]),
    ([$kappa$, $lambda$, $kappa^+$], [cardinals and the least cardinal greater than $kappa$]),
    ([$kappa + lambda$, $kappa dot lambda$, $kappa^lambda$], [cardinal addition, multiplication and exponentiation]),
    ([$omega$, $omega_1$], [the first infinite ordinal and the first uncountable ordinal]),
    ([$alpha + beta$, $alpha dot beta$, $alpha^beta$], [ordinal addition, multiplication and exponentiation]),
    ([$"cf"(kappa)$], [the cofinality of $kappa$]),
    ([$"Ord"$, $"Card"$], [the class of ordinals and the class of cardinals]),
  ),
  columns: (1.05fr, 3fr),
  header: ([Symbol], [Meaning]),
  size: 10pt,
)

*Lean cardinal and ordinal sizes.* In Lean, these are the types `Cardinal` and
`Ordinal`, with `#alpha` for cardinality and `omega` for the first infinite ordinal.