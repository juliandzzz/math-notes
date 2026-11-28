#import "/notes/common/bibliography.typ": bibliography-entries

= References and provenance <p12-references>

The bracketed identifiers below organize the textbooks, monographs, course notes, and papers referenced across Part XII (Core Chapters 1--12 and Extended Notes 1--4). These notes are original self-contained expositions: references serve as reading pointers and theorem sources, with proof status marked explicitly beside each result. Provenance records, edition details, and access terms are recorded in `textbook/part12/SOURCES.md`.

#bibliography-entries[
  + *[1]* Mitchel T. Keller and William T. Trotter, _Applied Combinatorics_, 2017 ed. (PDF generated 10 August 2017). #link("https://appliedcombinatorics.org/appcomb/")[appliedcombinatorics.org/appcomb] (#link("https://appliedcombinatorics.org/book-pdf/app-comb-2017.pdf")[PDF], CC BY-SA 4.0).

  + *[2]* Reinhard Diestel, _Graph Theory_, 6th ed., Graduate Texts in Mathematics 173. Springer, 2025 (author preview, June 2024). #link("https://diestel-graph-theory.com/basic.html?level=1")[Author preview page].

  + *[3]* Philippe Flajolet and Robert Sedgewick, _Analytic Combinatorics_. Cambridge: Cambridge University Press, 2009. #link("https://algo.inria.fr/flajolet/Publications/book.pdf")[Author/INRIA reading copy].

  + *[4]* G. H. Hardy and S. Ramanujan, "Asymptotic Formulae in Combinatory Analysis," _Proceedings of the London Mathematical Society_ (2) 17 (1918), 75--115. DOI: #link("https://doi.org/10.1112/plms/s2-17.1.75")[10.1112/plms/s2-17.1.75].

  + *[5]* Stasys Jukna, _Extremal Combinatorics: With Applications in Computer Science_, 2nd ed. Berlin: Springer, 2011. DOI: #link("https://doi.org/10.1007/978-3-642-17364-6")[10.1007/978-3-642-17364-6].

  + *[6]* Noga Alon and Joel H. Spencer, _The Probabilistic Method_, 4th ed. Hoboken, NJ: Wiley, 2016. #link("https://www.wiley.com/en-us/the-probabilistic-method-4th-edition-p-9781119062073")[Publisher page].

  + *[7]* B#("\u{00E9}")la Bollob#("\u{00E1}")s, _Random Graphs_, 2nd ed. Cambridge: Cambridge University Press, 2001. #link("https://www.cambridge.org/core/books/random-graphs/E21023008001CFA182CE666F5028489F")[Cambridge Core record].

  + *[8]* Svante Janson, Tomasz #("\u{0141}")uczak, and Andrzej Ruci#("\u{0144}")ski, _Random Graphs_. New York: Wiley-Interscience, 2000.

  + *[9]* Douglas B. West, _Introduction to Graph Theory_, 2nd ed. Upper Saddle River, NJ: Prentice Hall, 2001.

  + *[10]* Fan R. K. Chung, _Spectral Graph Theory_, CBMS Regional Conference Series in Mathematics 92. Providence, RI: American Mathematical Society, 1997. #link("https://www.ams.org/cbms/092")[AMS series page].

  + *[11]* Shlomo Hoory, Nathan Linial, and Avi Wigderson, "Expander Graphs and Their Applications," _Bulletin of the American Mathematical Society_ 43 (2006), 439--561. #link("https://www.cs.huji.ac.il/~nati/PAPERS/expander_survey.pdf")[Author copy].

  + *[12]* Hans L. Bodlaender, "A Tourist Guide through Treewidth," _Acta Cybernetica_ 11(1--2) (1993), 1--21. #link("http://acta.bibl.u-szeged.hu/12517/1/cybernetica_011_numb_001_002_001-021.pdf")[Journal PDF].

  + *[13]* Juho Hirvonen and Jukka Suomela, _Distributed Algorithms_, 2020. #link("https://jukkasuomela.fi/da2020/")[jukkasuomela.fi/da2020].

  + *[14]* Mohsen Ghaffari, _Distributed Algorithms_ (MIT 6.5250/18.437, Fall 2025) and _Distributed Graph Algorithms_ (DGA) course notes. #link("https://people.csail.mit.edu/ghaffari/DA25/")[Course page]; #link("https://people.csail.mit.edu/ghaffari/DA25/Notes/DGA.pdf")[DGA notes PDF].

  + *[15]* Michael Luby, "A Simple Parallel Algorithm for the Maximal Independent Set Problem," _SIAM Journal on Computing_ 15(4) (1986), 1036--1053.

  + *[16]* Nathan Linial, "Locality in Distributed Graph Algorithms," _SIAM Journal on Computing_ 21(1) (1992), 193--201.

  + *[17]* Andr#("\u{00E9}") Joyal, "Une th#("\u{00E9}")orie combinatoire des s#("\u{00E9}")ries formelles," _Advances in Mathematics_ 42 (1981).

  + *[18]* Fran#("\u{00E7}")ois Bergeron, Gilbert Labelle, and Pierre Leroux, _Combinatorial Species and Tree-like Structures_. Cambridge: Cambridge University Press, 1998.

  + *[19]* James Oxley, _Matroid Theory_, 2nd ed. Oxford: Oxford University Press, 2011.
]

== Asynchronous Distributed Computing, Byzantine Fault Tolerance, and Distributed Topology <p12-references-async-distributed>

#bibliography-entries[
  + *[20]* Maurice P. Herlihy and Jeannette M. Wing, "Linearizability: A Correctness Condition for Concurrent Objects," _ACM Transactions on Programming Languages and Systems 12(3)_ (1990). DOI: #link("https://doi.org/10.1145/78969.78972")[10.1145/78969.78972].

  + *[21]* Maurice Herlihy, "Wait-Free Synchronization," _ACM Transactions on Programming Languages and Systems 13(1)_ (1991). DOI: #link("https://doi.org/10.1145/114005.102808")[10.1145/114005.102808].

  + *[22]* Michael J. Fischer, Nancy A. Lynch, and Michael S. Paterson, "Impossibility of Distributed Consensus with One Faulty Process," _Journal of the ACM 32(2)_ (1985). DOI: #link("https://doi.org/10.1145/3149.214121")[10.1145/3149.214121].

  + *[23]* Marshall Pease, Robert Shostak, and Leslie Lamport, "Reaching Agreement in the Presence of Faults," _Journal of the ACM 27(2)_ (1980). DOI: #link("https://doi.org/10.1145/322186.322188")[10.1145/322186.322188].

  + *[24]* Cynthia Dwork, Nancy Lynch, and Larry Stockmeyer, "Consensus in the Presence of Partial Synchrony," _Journal of the ACM 35(2)_ (1988). DOI: #link("https://doi.org/10.1145/42282.42283")[10.1145/42282.42283].

  + *[25]* Miguel Castro and Barbara Liskov, "Practical Byzantine Fault Tolerance," _Proceedings of OSDI_ (1999). #link("https://www.usenix.org/conference/osdi-99/presentation/practical-byzantine-fault-tolerance")[Official record].

  + *[26]* Maofan Yin, Dahlia Malkhi, Michael K. Reiter, Guy Golan Gueta, and Ittai Abraham, "HotStuff: BFT Consensus with Linearity and Responsiveness," _Proceedings of PODC_ (2019). DOI: #link("https://doi.org/10.1145/3293611.3331591")[10.1145/3293611.3331591].

  + *[27]* Elizabeth Borowsky and Eli Gafni, "Immediate Atomic Snapshots and Fast Renaming," _Proceedings of PODC_ (1993). DOI: #link("https://doi.org/10.1145/164051.164056")[10.1145/164051.164056].

  + *[28]* Elizabeth Borowsky and Eli Gafni, "A Simple Algorithmically Reasoned Characterization of Wait-Free Computation (Extended Abstract)," _Proceedings of PODC_ (1997). DOI: #link("https://doi.org/10.1145/259380.259439")[10.1145/259380.259439].

  + *[29]* Elizabeth Borowsky and Eli Gafni, "Generalized FLP Impossibility Result for t-Resilient Asynchronous Computations," _Proceedings of STOC_ (1993). DOI: #link("https://doi.org/10.1145/167088.167119")[10.1145/167088.167119].

  + *[30]* Maurice Herlihy and Nir Shavit, "The Topological Structure of Asynchronous Computability," _Journal of the ACM 46(6)_ (1999). DOI: #link("https://doi.org/10.1145/331524.331529")[10.1145/331524.331529].

  + *[31]* Maurice Herlihy, Dmitry Kozlov, and Sergio Rajsbaum, _Distributed Computing Through Combinatorial Topology_. Morgan Kaufmann, 2014. #link("https://www.sciencedirect.com/book/monograph/9780124045781/distributed-computing-through-combinatorial-topology")[Official record].

  + *[32]* Eli Gafni and Sergio Rajsbaum, "Distributed Programming with Tasks," _Proceedings of OPODIS_ (2010). DOI: #link("https://doi.org/10.1007/978-3-642-17653-1_17")[10.1007/978-3-642-17653-1_17].
]
