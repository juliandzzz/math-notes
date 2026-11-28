#import "/notes/common/template.typ": solution

== Boolean Circuits and Non-Uniform Computation

#solution(<tcs-u2-exer-addition>)[
  A ripple-carry adder chains $n$ constant-size full adders starting at $c_0 = 0$, computing sum bit $s_i = x_i xor y_i xor c_i$ and carry $c_(i + 1) = (x_i and y_i) or ((x_i xor y_i) and c_i)$. Including the final carry gives $O(n)$ size and $O(n)$ depth. For $O(log n)$ depth, represent each carry map $T_i(c) = g_i or (p_i and c)$ by $g_i = x_i and y_i$ and $p_i = x_i xor y_i$. The composition $(g', p') compose (g, p) = (g' or (p' and g), p' and p)$ is associative. In a balanced tree, an upward pass composes the maps in each subtree and a downward pass sends to each child the composition of all maps preceding it, in their original order. Both passes together use $O(n)$ gates and $O(log n)$ depth. Each leaf then computes its carry and sum bit in $O(1)$ additional depth. To generate the circuit in logspace, pad the leaves to the next power of two with identity maps and number the full binary tree in heap order, so parents and children are obtained by binary index arithmetic.
]

#solution(<tcs-u2-exer-nand>)[
  The $16$ functions split into two constants and two projections (zero gates), two negated projections (one gate each), $"AND"$, $"NAND"$, $"OR"$, and $"NOR"$ (at most four gates by the De Morgan identities), two implications ($a => b$ is $a "NAND" (b "NAND" b)$, and swap the inputs for the other), two negated implications (negate the corresponding implication for one additional gate), and $"XOR"$ and $"XNOR"$. For $"XOR"$, let $t = a "NAND" b$; then $(a "NAND" t) "NAND" (b "NAND" t)$ computes $a xor b$ with four gates. Negate this output to get $"XNOR"$ with five. Replacing each gate independently therefore uses at most $5 s$ gates.
]

#solution(<tcs-u2-exer-advice>)[
  Suppose $(C_n)_(n >= 0)$ decides $L$ and $C_n$ has $p(n)$ gates. Use its binary description as $a_n$: enumerate gates in topological order and record their operations, predecessor indices, and the output index (which can name an input or a constant). With $n$ inputs and two constant source vertices, this takes $O((n + p(n) + 1) log(n + p(n) + 2))$ bits, a polynomial bound even when $p(n) = 0$. A polynomial-time evaluator computes $C_n(x)$ from this advice. For the converse, apply @tcs-u2-thm-p-in-ppoly to the polynomial-time machine $M$ on the encoded pair $(x, a_n)$, whose length for fixed $n$ is polynomially bounded and known. Hardwire the fixed advice and encoding bits, leaving $x$ as the only input to a polynomial-size circuit. At $n = 0$, $a_0$ is fixed and $C_0$ may simply be the corresponding constant.
]
