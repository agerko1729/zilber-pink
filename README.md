# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

[Build and check the Lean project](lean/README.md) · [Proved results and remaining obligations](lean/SCOPE.md) · [Graph comparisons in §8](lean/COMPARISON.md) · [Local dimension in §9](lean/GEOMETRY.md) · [Automated checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

**The general conjecture remains unproved in Lean.** Start with the [finite-union statement and unconditional cases](lean/ZilberPink/AtypicalLocus.lean), the [conditional theorems](lean/ZilberPink/AtypicalLocusReduction.lean) and the [guide to their exact hypotheses](lean/POWERS.md). There is a checked reduction to ordinary powers on a chosen realization of the moving adjoint. The auxiliary parameter variety can be omitted.

The [height guide](lean/HEIGHT.md) reduces the intrinsic-height estimate to arithmetic tests in a fixed degree. The [punctured-disk theorem](lean/QUOTIENT.md#period-limits-and-local-monodromy) proves extension for finite monodromy and escape from compact sets for infinite-order monodromy.

The [sector argument](lean/SECTORS.md) bounds marked tensor height in terms of intrinsic height and logarithmic depth. The [jet argument](lean/JETS.md) proves equivalence to a local rank test and a lattice estimate for translates. The arithmetic construction and size estimates remain open.

The library proves the following cases and implications in a coordinate model of integral variations.

- [Arithmetic curve and direct image](lean/REALIZATION.md#a-curve-detecting-monodromy-in-4). A curve surjects on the topological fundamental group. On an arithmetic base, one number field contains the indicated equations and marked points. The [integral pointed trace system](lean/TRACE.md#integral-hodge-realization-of-the-pointed-trace) and [analytic descent through a finite cover](lean/DESCENT.md#descent-through-a-finite-cover-of-an-open-set) are also checked. The Galois trace comparison and algebraic realization remain open.
- [Period comparison and the compact reduction](lean/PERIOD.md). Lean derives both conclusions on smooth compact arithmetic bases from three estimates on weight-zero systems with full monodromy Lie algebra. It proves the reduction to a bound on Hodge heights, low equations for a projective comparison section and a linear upper bound on mean jet order. **The three estimates and the requisite arithmetic patches remain hypotheses.** A [conditional obstruction](lean/COMPARISON.md#an-obstruction-from-a-fixed-factor) shows why arithmetic descent after arbitrary complex pullback needs care.
- [Chosen arithmetic quotient](lean/QUOTIENT.md). The [formal target](lean/ZilberPink/ArithmeticFiniteness.lean) tests the period-image closure in the connected domain of the generic Mumford–Tate group. Lean reduces each rational arithmetic group to integral isometries, preserving the chosen quotient and both atypical classes. This includes finite extensions and allows torsion.
- [Unconditional cases](lean/ZilberPink/DomainFiniteness.lean). Both classes are empty if the lattice rank is at most three, the period dimension is zero, or the generic domain has dimension at most one.
- [Singular periods in any dimension](lean/QUOTIENT.md#local-equations-in-every-period-dimension). On a smooth compact base, the preimage of the singular locus of the whole image is proper and Zariski closed, including at levels with torsion. No geometric hypothesis on the singular preimage remains on compact bases.
- [Full period dimension on compact bases](lean/ZilberPink/CompactFullDomain.lean). Both finiteness conclusions hold whenever the period rank equals the generic domain dimension. The numerical class is empty. The combined locus is exactly the singular preimage. At torsion-free level it too is empty.
- [Arbitrary smooth bases in period dimension one](lean/CURVES.md). One curve detects the numerical exceptions and the group drops at singular periods. Every individual period fiber is algebraic, even without compactness.
- [Compact bases in period dimension one](lean/ZilberPink/DomainCurves.lean). In arbitrary lattice rank, both conclusions together are equivalent to finiteness of the distinct period values at which orbit dimension drops by at least two.
- [Bounded tensors and Hodge bases](lean/TENSORS.md). On every smooth projective base the two conclusions are equivalent to bounded generic basis sizes for the maximal members of both classes, after integral isometries to one reference lattice. Lean proves a uniform bound on the tensor degrees. The bound on **basis sizes** remains open.
- [Projective algebraicity](lean/ALGEBRAICITY.md). Lean proves set-theoretic Chow and the needed algebraicity of bounded Hodge-class images on smooth projective bases of every dimension.
- [Small moving orbit](lean/ZilberPink/SMDomain.lean). On any smooth base both classes are empty if the moving orbit dimension is at most one and the level preserves the monodromy Lie algebra. This includes the usual level generated by monodromy and integral domain points when the monodromy Lie algebra has dimension at most three. In that dimension range both finiteness conclusions hold at every allowed level on compact bases and [open restrictions](lean/ZilberPink/MOExtension.lean) of variations with smooth compact extensions.
- [Fixed part and monodromy](lean/MOVING.md#algebraic-monodromy). On every smooth base the Hodge components of a vector with finite monodromy orbit commute with transport. The moving derived variation realizes the monodromy Lie algebra. Its generic and monodromy Lie algebras agree. If its orbit dimension equals the original period dimension, the numerical class is empty.
- [Dyadic trace comparison](lean/TRACE.md). For a semisimple integral representation Lean constructs a continuous pointed system with the original trace coefficients. It proves the displacement estimate used to compare arithmetic substitutions. The two required Hodge measurement bounds remain open.
- [Local monodromy and fixed-base finiteness](lean/MONODROMY.md). The matrix of a turn around any holomorphic punctured disk is quasi-unipotent. On every fixed smooth base in the model, only finitely many rational local systems up to isomorphism underlie integral pure variations of a given rank. On a fixed stable arithmetic model this reduces the [joint-power finiteness tests](lean/ZilberPink/AADFinite.lean) to finitely many variations per rank. The tests still involve unbounded powers and all arithmetic inputs.
- [Energy on a punctured line](lean/ENERGY.md). Bounds for short traces and a quantitative positive lower bound hold for the differentiable infimum on a compact region and for a weaker scalar relaxation. The lower bound needs integer traces, a nondegenerate trace pairing and infinite image. Both infima detect finite image in the semisimple integral case. For an [integral variation on the punctured line](lean/ZilberPink/YPVariation.lean), compact energy vanishes exactly when the period rank is zero. An [integrable competitor](lean/ZilberPink/ZKWhole.lean) always exists. The differentiable infimum on the whole line has the same vanishing criterion and is [locally Lipschitz](lean/ZilberPink/ZVLine.lean) under motion of the punctures. Variation of the manuscript’s Sobolev infimum and the geometric estimates on the parameter covers remain open.
- [Character criterion and Betti square](lean/REALIZATION.md). Given the stated comparison with the loop matrices, finite trace orbit is equivalent to a unique bracket-preserving extension after shrinking the overgroup. Lean constructs the multiplicity-free integral Betti variation on the square with a cyclic Hodge vector and recovers the moving system on the diagonal. The compatible arithmetic and filtered de Rham objects remain open.
- [Filtered descent](lean/DESCENT.md). The scalar tests on a diagram of subspaces and arrows are equivalent to a common change of basis giving algebraic coordinates. Applied to horizontal jets, they give a local analytic isomorphism under explicit rational differential equations. Lean also proves uniqueness for the Betti recovery under explicit tests on a parameter family of flags. Producing the arithmetic tests and the global filtered isomorphism remains open.
- [Separation of parameters](lean/PARAMETERS.md). Lean proves polynomial vanishing-order bounds for nonlinear polynomial and rational vector fields. It gives quantitative separation arbitrarily near the algebraic starting point of a regular leaf chart, with the hypotheses on the chart and its image stated in the guide.
- [General implication](lean/ZilberPink/MRConclusion.lean). Three premises remain open together. They concern realization on a stable total space, finiteness on its arithmetic powers, and Hodge and period geometry on noncompact bases. For existing variations an [inclusion on loop representations](lean/ZilberPink/MRInclusion.lean) suffices in the transfer. [Explicit tensor subquotients](lean/ZilberPink/TSArithmetic.lean) are also covered.
- [From arithmetic to complex inputs](lean/COMPARISON.md#powers-and-complex-inputs). Finiteness on one high fiber power gives a uniform bound on all fibers. For a class of pure variations on stable models closed under the indicated powers, finiteness on arithmetic inputs implies finiteness on arbitrary complex inputs. The [reduction on a cover](lean/ZilberPink/CFConclusion.lean) still assumes a suitable arithmetic realization, finiteness on its powers and additional geometry on noncompact bases.
- [Graph comparison route](lean/ZilberPink/ArithmeticReduction.lean). The hypotheses left in the remaining cases concern algebraicity, a proper closed singular preimage and arithmetic comparison families. A [counterexample](lean/ZilberPink/AffineObstruction.lean) rules out demanding an ordinary comparison graph for every nonarithmetic subvariety of the original variation. On the auxiliary arithmetic model the [estimates on optima](lean/ZilberPink/OptimalGraphEstimates.lean) are themselves equivalent to finiteness and arithmetic descent there. The general analytic and arithmetic constructions are incomplete.

## What the claim depends on

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority.

## Where to start

- §1 states the conjecture and explains the dependencies. Appendix B links each principal input to the cited source.
- §§2–7 construct an arithmetic system whose restriction contains the Lie algebra of connected monodromy. Proposition 7.1 states exactly which inclusion is needed.
- Readers interested in the finiteness deduction can start with Proposition 7.1 and the comparison hypothesis of Theorem 8.1, then read §§8–9. The last argument is in §9.3.

## Build

The ZIP contains the same standalone `main.tex` as this repository. The bibliography is inline. No other project files or shell escape are required. A TeX Live build command is

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF was built and checked with Tectonic 0.17.0 (XeTeX). Run `tectonic main.tex` to produce `main.pdf`. Page breaks may vary with the TeX distribution.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
