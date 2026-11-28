#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": data-table

#part-opening([Reading Map])

The four notes deepen constructions from the Core chapters. The numbers below are
their printed note numbers.

#set text(size: 9.5pt)
#data-table(
  (
    ([1], [Inductive types and mathematical structures], [1.2; 8.4--8.5; 17.6], [13.2; 18.4], [7.1--7.10; 8.1--8.11; 9.1--9.3; 10.1--10.10]),
    ([2], [Cardinals, ordinals, and choice], [---], [---], [---]),
    ([3], [Advanced model theory and expressive power], [4.1--4.3; 15.1; 17.1], [10.1], [3.3; 7.1--7.2]),
    ([4], [Proof theory: sequent calculus and normal forms], [2.2--2.8; 6.1--6.8], [8.1--8.6; 16.5--16.7], [2.3; 3.1--3.4; 5.1--5.6]),
  ),
  columns: (0.55fr, 2.1fr, 1.35fr, 1.25fr, 1fr),
  header: ([Note], [Title], [MLC], [LAMR], [TPIL]),
)

#heading(level: 2, numbering: none, outlined: false)[Additional reference]

- Open Logic Project: #link("https://openlogicproject.org/")[openlogicproject.org] (Note 2)

Note 2 uses the Open Logic Project's *Set Theory: An Open Introduction* as an
additional reference; its Reading Guide records the exact chapter and section
mapping. Notes 3 and 4 were previously the first two Part III Extended Notes;
they now follow the Part I chapters whose material they deepen.
