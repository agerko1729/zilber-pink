# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

[Build and check the Lean project](lean/README.md) · [Proved results and remaining obligations](lean/SCOPE.md) · [Graph comparisons in §8](lean/COMPARISON.md) · [Local dimension in §9](lean/GEOMETRY.md) · [Automated checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

**The general conjecture remains unproved in Lean.** The library proves the following cases and implications in a coordinate model of integral variations.

- [Chosen arithmetic quotient](lean/QUOTIENT.md). The [formal target](lean/ZilberPink/ArithmeticFiniteness.lean) tests the period-image closure in the connected domain of the generic Mumford–Tate group. Lean reduces each rational arithmetic group to integral isometries, preserving the chosen quotient and both atypical classes. This includes finite extensions and allows torsion.
- [Unconditional cases](lean/ZilberPink/DomainFiniteness.lean). Both classes are empty if the lattice rank is at most three, the period dimension is zero, or the generic domain has dimension at most one.
- [Singular periods in any dimension](lean/QUOTIENT.md#local-equations-in-every-period-dimension). On a smooth compact base, the preimage of the singular locus of the whole image is proper and Zariski closed, including at levels with torsion. No geometric hypothesis on the singular preimage remains on compact bases.
- [Full period dimension on compact bases](lean/ZilberPink/CompactFullDomain.lean). Both finiteness conclusions hold whenever the period rank equals the generic domain dimension. The numerical class is empty. The combined locus is exactly the singular preimage. At torsion-free level it too is empty.
- [Compact bases in period dimension one](lean/ZilberPink/DomainCurves.lean). In arbitrary lattice rank, both conclusions together are equivalent to finiteness of the distinct period values at which orbit dimension drops by at least two.
- [Bounded tensors and Hodge bases](lean/TENSORS.md). On every smooth projective base the two conclusions are equivalent to bounded generic basis sizes for the maximal members of both classes, after integral isometries to one reference lattice. Lean proves a uniform bound on the tensor degrees. The bound on **basis sizes** remains open.
- [Projective algebraicity](lean/ALGEBRAICITY.md). Lean proves set-theoretic Chow and the needed algebraicity of bounded Hodge-class images on smooth projective bases of every dimension.
- [Small monodromy](lean/ZilberPink/MOSmall.lean). If the monodromy Lie algebra has dimension at most three, both conclusions hold in arbitrary lattice rank on a smooth compact base. This and the full period dimension result extend to [open restrictions](lean/ZilberPink/GOCompactExtension.lean) of variations on smooth compact models.
- [Algebraic monodromy](lean/MOVING.md#algebraic-monodromy). On compact bases Lean constructs the moving adjoint of monodromy, proves equality of its generic and monodromy Lie algebras, and separates a period-zero complement. The [general implication](lean/ZilberPink/MOConclusion.lean) is conditional on two noncompact fixed-part properties, Hodge and period geometry, and arithmetic realization with estimates. [Transfer through explicit tensor subquotients](lean/ZilberPink/TSArithmetic.lean) is proved for existing pure variations.
- [Moving and fixed parts](lean/MOVING.md). Lean constructs an integral variation on the generic derived Lie algebra with the original optimality defect. It separates a largest period-zero subsystem in reference markings. If the moving orbit dimension is at most one, the numerical class is empty and both conclusions follow on compact bases. The general [moving-part implication](lean/ZilberPink/EAConclusion.lean) is conditional.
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
