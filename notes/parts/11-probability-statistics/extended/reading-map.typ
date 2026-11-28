#import "/notes/common/template.typ": part-opening
#import "/notes/common/tables.typ": guide-table

#part-opening([Reading Map])

Extended Note A builds on the probability spaces, conditional expectation,
martingales, Brownian motion, and It#("\u{00F4}")-integral conventions of Core Chapters 1--2,
covering ergodic invariant measures, large deviations, Gaussian fields, a linear
stochastic heat equation, and Curie--Weiss statistical mechanics. Notes B--E
branch into categorical probability, information geometry, high-dimensional
probability and random matrices, and Euclidean quantum field theory. The final
four notes split into three routes: noncommutative probability and tensor models
(@p11-note-free-prob-tensors), stochastic geometry and analysis
(@p11-note-sle-singular-spde and @p11-note-stochastic-malliavin, with the latter
supplying martingale and SDE tools independently of SLE/SPDE), and lattice models
and critical scaling (@p11-note-stat-mech-cft).

#guide-table((
  ([Extended A. Ergodic theory and invariant measures], [Walters, *An Introduction to Ergodic Theory*, Krengel, *Ergodic Theorems*], [Measure-preserving maps and flows, invariant and ergodic measures, mean and pointwise ergodic theorems]),
  ([Large deviations and Cram#("\u{00E9}")r's theorem], [Dembo and Zeitouni, *Large Deviations Techniques and Applications*, Ch. 2; Ellis, *Entropy, Large Deviations, and Statistical Mechanics*], [Rate functions, the large-deviation principle, Cram#("\u{00E9}")r's theorem, exponential tilting, and sample-mean applications]),
  ([Gaussian fields and stochastic PDEs], [Rasmussen and Williams, *Gaussian Processes for Machine Learning*, Ch. 2; Adler and Taylor, *Random Fields and Geometry*; Da Prato and Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.], [Covariance kernels, Gaussian random fields, continuity, stochastic heat equation, and the limits of the cited existence theory]),
  ([Statistical-mechanics connection], [Ellis, *Entropy, Large Deviations, and Statistical Mechanics*], [Gibbs measures and partition functions, pressure, and a mean-field Curie--Weiss large-deviation calculation]),
  ([Extended B. Giry monad and Markov categories], [Giry (1982); Fritz, *Adv. Math.* 370 (2020)], [Markov kernels, Kleisli composition, Giry monad, disintegration, Bayes' rule, and categorical sufficiency]),
  ([Extended C. Information theory and information geometry], [Cover--Thomas; Polyanskiy--Wu; Amari, *Information Geometry and Its Applications*], [Shannon entropy, $f$-divergences, Data Processing and Pinsker's inequalities, Fano lower bounds, and dually flat Fisher--Rao geometry of exponential families]),
  ([Extended D. High-dimensional probability and random matrices], [Vershynin, *High-Dimensional Probability*; Boucheron--Lugosi--Massart; Anderson--Guionnet--Zeitouni], [Sub-Gaussian/sub-exponential concentration, McDiarmid and Gaussian Lipschitz bounds, Johnson--Lindenstrauss, and Wigner's semicircle law]),
  ([Extended E. Euclidean QFT, renormalization, and supergeometry], [Glimm--Jaffe; Costello; Henneaux--Teitelboim], [Reflection positivity, renormalization, and Grassmann and BRST methods]),
  ([Extended F. Free Probability, Weingarten Calculus, Tensor Networks, and Quantum Error Correction], [Nica--Speicher; Collins--Sniady; Harlow], [Free cumulants, Haar moments, tensor networks, and quantum error correction]),
  ([Extended G. Schramm-Loewner Evolution and Singular Stochastic PDEs], [Lawler; Hairer; Gubinelli--Imkeller--Perkowski], [Loewner martingales, renormalized products, and reconstruction]),
  ([Extended H. Continuous-Time Stochastic Calculus, SDEs, and Malliavin Calculus], [Revuz--Yor; Karatzas--Shreve; Nualart], [Continuous martingales, change of measure, SDE uniqueness, and Malliavin calculus]),
  ([Extended I. Rigorous Statistical Mechanics, Phase Transitions, and Conformal Field Theory], [Georgii; Baxter; Di Francesco--Mathieu--S#("\u{00E9}")n#("\u{00E9}")chal], [Gibbs specifications, Ising criticality, Lee--Yang zeros, and minimal models]),
),
  columns: (1.2fr, 2.2fr, 2.0fr),
  header: ([*Topic*], [*Further reading*], [*Developed in the note*]),
  size: 8.5pt,
  ragged: true,
)
