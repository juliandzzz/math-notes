#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 2 --- Sets and Constructions])

#solution(<co2-exer-roster-build>)[
  The elements of $U$ satisfying the evenness condition are exactly $2$, $4$, and $6$. Hence the set-builder description and the roster description have the same members, so extensionality gives $A=\{2,4,6\}$.
]

#solution(<co2-exer-mutual-inclusion>)[
  If $A=B$, every member of $A$ is a member of $B$ and every member of $B$ is a member of $A$, so both inclusions hold. Conversely, suppose both inclusions hold. For any $x in U$, the first inclusion gives $x in A -> x in B$, and the second gives $x in B -> x in A$. Thus $x in A <=> x in B$ for every $x in U$, and extensionality yields $A=B$.
]

#solution(<co2-exer-compute-operations>)[
  Applying the definitions directly to $U=\{a,b,c,d,e\}$, $A=\{a,b,c\}$, and $B=\{b,d\}$ gives

  $ A union B=\{a,b,c,d\}, quad A inter B=\{b\}, quad A without B=\{a,c\}, quad B^c_U=\{a,c,e\}. $
]

#solution(<co2-exer-difference-union>)[
  Fix $x in U$. Then

  $ x in A without (B union C) <=> (x in A and not (x in B or x in C)) $

  $ <=> (x in A and x in.not B and x in.not C) <=> x in (A without B) inter (A without C). $

  Extensionality turns this equivalence for every $x in U$ into the required equality.
]

#solution(<co2-exer-powerset-intersection>)[
  A set $X$ belongs to $cal(P)(A inter B)$ exactly when $X subset.eq A inter B$. This inclusion holds exactly when every member of $X$ belongs to both $A$ and $B$, which is equivalent to the two inclusions $X subset.eq A$ and $X subset.eq B$. Those two inclusions say precisely that $X$ belongs to both $cal(P)(A)$ and $cal(P)(B)$. The two sides therefore have the same members, so they are equal by extensionality.
]