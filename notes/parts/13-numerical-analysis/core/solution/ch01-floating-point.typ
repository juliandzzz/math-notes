#import "/notes/common/template.typ": solution

== Chapter 1

*1.1.* $gamma_999=999u/(1-999u)approx 1.11 times 10^(-13)$. The theorem is an absolute bound proportional to $sum_i|x_i|$; it becomes a relative bound only after dividing by the magnitude of the exact sum, and that ratio can be enormous when cancellation makes the sum small.

*1.2.* The stable roots are $-10^16$ and $-10^(-16)$, whose product is 1. The check confirms this instance to the printed precision only. Backward stability is a quantified guarantee over a specified set of inputs and a stated floating-point model, not a property proved by one output.

*1.3.* The real sum is 1. The left grouping produces 1.0; the right grouping first rounds $-10^16+1$ to $-10^16$, then produces 0.0. Storing the values separately does not alter the specified additions but prevents compiler reassociation only if the language/compiler's strict floating-point rules are honored.
