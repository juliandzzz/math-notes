// The complete textbook: Parts I--XVI in one Typst document.
//
//   just book            -> build/math-notes.pdf
//   typst compile --root . --no-pdf-tags notes/main.typ build/math-notes.pdf
//
// This is the canonical publication output: one cover, one global contents,
// one continuous page count, and one set of numbered environments. The standalone
// entry point for each Part composes the same content modules used below.
//
// The book has two halves and no divider between them. The first half is the
// Core Notes of all sixteen Parts in curriculum order, each followed by that
// Part's answers as an unnumbered "Selected Solutions" chapter. The second half
// is the Extended Notes of all sixteen Parts in the same order: each Part's block
// opens with the Part's name and holds its notes, its own "Selected Solutions"
// where one exists, and its reference list. Composition
// functions keep Part-local heading numbering and Typst presentation rules
// scoped to their own content.

#import "/notes/common/template.typ": book-main, toc, part-page
#import "/notes/parts/01-foundations/content.typ" as part1
#import "/notes/parts/02-category-theory/content.typ" as part2
#import "/notes/parts/03-logic-computability/content.typ" as part3
#import "/notes/parts/04-algebra-representation/content.typ" as part4
#import "/notes/parts/05-topology-homology/content.typ" as part5
#import "/notes/parts/06-real-analysis/content.typ" as part6
#import "/notes/parts/07-complex-harmonic-analysis/content.typ" as part7
#import "/notes/parts/08-differential-equations/content.typ" as part8
#import "/notes/parts/09-differential-geometry/content.typ" as part9
#import "/notes/parts/10-algebraic-geometry/content.typ" as part10
#import "/notes/parts/11-probability-statistics/content.typ" as part11
#import "/notes/parts/12-discrete-mathematics/content.typ" as part12
#import "/notes/parts/13-numerical-analysis/content.typ" as part13
#import "/notes/parts/14-optimization-control/content.typ" as part14
#import "/notes/parts/15-asymptotic-methods/content.typ" as part15
#import "/notes/parts/16-theoretical-computer-science/content.typ" as part16

#show: book-main.with(
  title: "Mathematics Notes",
  subtitle: "Logic, structures, analysis, geometry, and computation",
  author: "",
)

#toc(depth: 1)

// Book-level preface: reader contract, baseline assumptions, and reading routes.
#include "/notes/frontmatter/preface.typ"

// -- Core Notes: Parts I--XVI, in order, each with its answers ---------
// Part I--II: the construction route from logic to category theory.
#part-page("Foundations of Mathematics", "I")
#part1.frontmatter()
#part1.core()
#part1.solutions()

#part-page("Category Theory and Universal Constructions", "II")
#part2.frontmatter()
#part2.core()
#part2.solutions()

// Part III: the computability / type-theory branch built on Part I's logic.
#part-page("Computability and Type Theory", "III")
#part3.frontmatter()
#part3.core()
#part3.solutions()

// Part IV--V: algebra, then topology and homological algebra.
#part-page("Algebra and Representation Theory", "IV")
#part4.frontmatter()
#part4.core()
#part4.solutions()

#part-page("Topology and Homological Algebra", "V")
#part5.frontmatter()
#part5.core()
#part5.solutions()

// Part VI--VIII: analysis in increasing structural depth, then the unified
// differential-equations sequence (ODE Core, then PDE Core as Chapter 4).
#part-page("Real Analysis, Measure Theory, and Functional Analysis", "VI")
#part6.frontmatter()
#part6.core()
#part6.solutions()

#part-page("Complex and Harmonic Analysis", "VII")
#part7.frontmatter()
#part7.core()
#part7.solutions()

#part-page("Differential Equations and Dynamics", "VIII")
#part8.frontmatter()
#part8.core()
#part8.solutions()

// Part IX--X: geometry and Lie theory, then number theory and arithmetic geometry.
#part-page("Geometry and Lie Theory", "IX")
#part9.frontmatter()
#part9.core()
#part9.solutions()

#part-page("Number Theory and Arithmetic Geometry", "X")
#part10.frontmatter()
#part10.core()
#part10.solutions()

// Part XI--XVI: the specialized subjects.
#part-page("Probability and Statistics", "XI")
#part11.frontmatter()
#part11.core()
#part11.solutions()

#part-page("Discrete Mathematics", "XII")
#part12.frontmatter()
#part12.core()
#part12.solutions()

#part-page("Numerical Analysis and Scientific Computing", "XIII")
#part13.frontmatter()
#part13.core()
#part13.solutions()

#part-page("Optimization and Optimal Control", "XIV")
#part14.frontmatter()
#part14.core()
#part14.solutions()

#part-page("Asymptotic Methods and Perturbation Theory", "XV")
#part15.frontmatter()
#part15.core()
#part15.solutions()

#part-page("Theoretical Computer Science", "XVI")
#part16.frontmatter()
#part16.core()
#part16.solutions()

// -- Extended Notes: one block per Part, with its answers and references -----
#part1.extended(part: part1.part-info)
#part1.solutions-extended()
#part1.references()

#part2.extended(part: part2.part-info)
#part2.solutions-extended()
#part2.references()

#part3.extended(part: part3.part-info)
#part3.solutions-extended()
#part3.references()

#part4.extended(part: part4.part-info)
#part4.solutions-extended()
#part4.references()

#part5.extended(part: part5.part-info)
#part5.references()

#part6.extended(part: part6.part-info)
#part6.solutions-extended()
#part6.references()

#part7.extended(part: part7.part-info)
#part7.solutions-extended()
#part7.references()

#part8.extended(part: part8.part-info)
#part8.solutions-extended()
#part8.references()

#part9.extended(part: part9.part-info)
#part9.solutions-extended()
#part9.references()

#part10.extended(part: part10.part-info)
#part10.references()

#part11.extended(part: part11.part-info)
#part11.solutions-extended()
#part11.references()

#part12.extended(part: part12.part-info)
#part12.references()

#part13.extended(part: part13.part-info)
#part13.solutions-extended()
#part13.references()

#part14.extended(part: part14.part-info)
#part14.references()

#part15.extended(part: part15.part-info)
#part15.references()

#part16.extended(part: part16.part-info)
#part16.references()
