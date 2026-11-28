// Selected answers accompany the Core exercises. Full solutions are
// intentionally not supplied; the exercises remain part of the course's work.

#import "/notes/common/template.typ": solution

#solution(<ra-u01-ex-nested>)[
  The left endpoints increase and are bounded above by every right endpoint.
  Put $x=sup_n a_n$. For each fixed $k$, every $a_n<=b_k$: if $n>=k$, nestedness
  gives $a_n in I_k$; if $n<k$, $a_n<=a_k<=b_k$. Thus $x<=b_k$, and by
  definition $a_k<=x$. Hence $x in I_k$ for every $k$. If $x,y$ both lie in
  every interval, then $|x-y|<=b_n-a_n->0$, so $x=y$.
]
