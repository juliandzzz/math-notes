#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Informal mathematics treats sets, functions, numbers, and proofs as transparent background furniture until subtle failures force precision: swapping two quantifiers flips truth to falsehood, naive set comprehension collapses into Russell's paradox, and inductive definitions become circular unless existence and uniqueness are proved rather than assumed. Before building algebra, topology, or analysis on top of these objects, one needs a single disciplined foundation where every statement has an unambiguous syntax, every construction is justified from explicit rules, and every proof can in principle be checked mechanically.

Part I supplies that bedrock in dependency order. It moves from propositional and first-order logic through sets, relations, orderings, functions, inductive types, and algebraic signatures, and then turns logic back onto itself via Tarski semantics, soundness, completeness, and compactness. The payoff is both conceptual and practical: later Parts inherit one shared vocabulary without hidden circularities, and the formal metatheory prepares the ground for both Part III's computability and type theory and the book's Lean 4 companion.
