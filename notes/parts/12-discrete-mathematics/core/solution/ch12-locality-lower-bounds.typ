#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 12 --- Locality and Complexity Lower Bounds])

#solution(<dm-lb-exer-congest>)[
  If one edge is the entire cut, then in each CONGEST round at most $B log n$ bits travel in either direction. Thus over $r$ rounds at most $B r log n$ bits cross in one specified direction and at most $2B r log n$ bits cross in both directions combined. The constant $B$ is the fixed constant in the message-size convention. In LOCAL there is no per-edge message-size bound, so this counting argument gives no bound on the amount of information crossing the edge in one round.

  To turn the CONGEST capacity bound into a round lower bound, a problem-specific argument must show that the output on one side depends on enough information initially held on the other side (or reduce a two-party communication problem to the graph task). The channel bound alone does not imply that an algorithm needs to send any particular number of bits.
]