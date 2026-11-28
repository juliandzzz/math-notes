#import "/notes/common/bibliography.typ": bibliography-entries

= References and provenance <oc-references>

The bracketed identifiers name the sources cited in the chapters. All course prose, proofs, examples, and exercises are original: references serve as reading pointers and theorem sources rather than claims that every cited result is proved here. Exact inspected sections, access dates, and license limits are recorded in `textbook/part14/SOURCES.md`.

== Course sources <oc-references-sources>

#bibliography-entries[
  - *[1]*#metadata(none) <oc-ref-1> Stephen Boyd and Lieven Vandenberghe, _Convex Optimization_. Cambridge: Cambridge University Press, 2004. DOI: #link("https://doi.org/10.1017/CBO9780511804441")[10.1017/CBO9780511804441]. #link("https://web.stanford.edu/~boyd/cvxbook/")[Author page and public reading copy] (Cambridge University Press copyright; not an open-license claim).
  - *[2]*#metadata(none) <oc-ref-2> Stanford EE364b (course originally developed by Stephen Boyd; official course page lists instructor Mert Pilanci), _Newton's Method and Self-Concordance_, lecture slides. #link("https://web.stanford.edu/class/ee364b/lectures/newton_self-concordance.pdf")[Slide PDF]\; #link("https://web.stanford.edu/class/ee364b/lectures.html")[EE364b lecture index].
  - *[3]*#metadata(none) <oc-ref-3> Neal Parikh and Stephen Boyd, _Proximal Algorithms_, Stanford lecture slides (based on the 2014 _Foundations and Trends in Optimization_ monograph). #link("http://stanford.edu/~boyd/papers/pdf/prox_slides.pdf")[Slide PDF]\; #link("https://web.stanford.edu/~boyd/papers/prox_algs.html")[Monograph landing page].
  - *[4]*#metadata(none) <oc-ref-4> Stephen Boyd, Almir Mutapcic, with additions by John Duchi, _Stochastic Subgradient Methods_, Stanford EE364b course notes, Spring 2017--2018 (2018-04-12). #link("https://web.stanford.edu/class/ee364b/lectures/stoch_subgrad_notes.pdf")[Course notes PDF].
  - *[5]*#metadata(none) <oc-ref-5> MIT OpenCourseWare, _15.053 Optimization Methods in Management Science_, Spring 2013 (instructors James Orlin and Ebrahim Nasrabadi). #link("https://ocw.mit.edu/courses/15-053-optimization-methods-in-management-science-spring-2013/pages/lecture-notes/")[MIT OCW lecture index] (CC BY-NC-SA 4.0, excluding marked third-party content).
  - *[6]*#metadata(none) <oc-ref-6> Dimitri P. Bertsekas, _Network Optimization: Continuous and Discrete Models_. Athena Scientific, 1998. #link("https://web.mit.edu/dimitrib/www/netbook_Full_Book_NEW.pdf")[Author-hosted MIT reading copy] (all rights reserved; not an open-license claim).
  - *[7]*#metadata(none) <oc-ref-7> MIT OpenCourseWare, _16.323 Principles of Optimal Control_, Spring 2008 (instructor Jonathan P. How). #link("https://ocw.mit.edu/courses/16-323-principles-of-optimal-control-spring-2008/pages/lecture-notes/")[MIT OCW lecture index] (CC BY-NC-SA 4.0, excluding marked third-party content).
  - *[8]*#metadata(none) <oc-ref-8> Daniel Liberzon, _Calculus of Variations and Optimal Control Theory: A Concise Introduction_, author-hosted UIUC course text (course taught 2005--2010; HTML edition started 2010-12-20). #link("https://liberzon.csl.illinois.edu/teaching/cvoc/cvoc.html")[Online text]\; #link("https://liberzon.csl.illinois.edu/teaching/cvoc.pdf")[PDF].
  - *[9]*#metadata(none) <oc-ref-9> Adam Shwartz, _Lecture Notes: Control of Stochastic Processes_, Electrical Engineering, Technion, version 2006. #link("https://webee.technion.ac.il/~adam/GRADUATES/048913/lectures.pdf")[Course notes PDF] (personal learning and research permission only).
]

== Additional theorem references <oc-references-theorems>

#bibliography-entries[
  - *[10]*#metadata(none) <oc-ref-10> R. Tyrrell Rockafellar, _Convex Analysis_. Princeton: Princeton University Press, 1970. Theorem 23.8 (subdifferential sum rule under relative-interior qualification).
  - *[11]*#metadata(none) <oc-ref-11> Ioannis Karatzas and Steven E. Shreve, _Brownian Motion and Stochastic Calculus_, 2nd ed., Graduate Texts in Mathematics 113. New York: Springer, 1991. Theorem 3.3.6 (multidimensional It#("\u{00F4}") formula).
]

== Chapter-to-source map <oc-references-map>

- *Chapters 1--3:* Convex geometry, optimality, duality, KKT, and Slater --- #link(<oc-ref-1>)[[1]], #link(<oc-ref-10>)[[10]].
- *Chapter 4:* First-order, proximal, Newton, and stochastic methods --- #link(<oc-ref-1>)[[1]]--#link(<oc-ref-4>)[[4]].
- *Chapter 5:* Polyhedra, LP duality, complementary slackness, sensitivity --- #link(<oc-ref-1>)[[1]], #link(<oc-ref-5>)[[5]].
- *Chapter 6:* Integer relaxations, branching, cuts, flows, and TU --- #link(<oc-ref-5>)[[5]], #link(<oc-ref-6>)[[6]].
- *Chapter 7:* Finite-horizon Bellman recursion, MDPs, and contraction --- #link(<oc-ref-7>)[[7]], #link(<oc-ref-9>)[[9]].
- *Chapter 8:* Pontryagin principle, deterministic HJB, and stochastic HJB --- #link(<oc-ref-7>)[[7]], #link(<oc-ref-8>)[[8]], #link(<oc-ref-11>)[[11]].