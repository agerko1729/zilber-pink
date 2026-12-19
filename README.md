# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

[Build and check the Lean project](lean/README.md) · [Proved results and remaining obligations](lean/SCOPE.md) · [Galois action on curves](lean/COVERS.md) · [Graph comparisons in §8](lean/COMPARISON.md) · [Local dimension in §9](lean/GEOMETRY.md) · [Automated checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

**The general conjecture remains unproved in Lean.** The [target](lean/ZilberPink/AtypicalLocus.lean) is a finite-union assertion in a coordinate model. The [general reduction](lean/ZilberPink/DominantPresentations.lean) assumes arithmetic realization with estimates on powers and the existence of [dominant maps from bases with crossing presentations](lean/QUOTIENT.md#descent-along-a-dominant-map) and torsion-free pullback monodromy. The [scope guide](lean/SCOPE.md) also explains the limits of the coordinate model.

| Where to look | What Lean checks |
| --- | --- |
| [Unconditional cases](lean/README.md#results-without-the-general-comparison-hypotheses) | Small rank, zero period dimension, small orbit dimension and compact bases of full period rank |
| [Period dimension one](lean/CURVES.md) | Algebraicity of the equal-period relation, a projective curve classifying periods on a dense open, and a test of finiteness on any smooth curve with nonconstant period |
| [Higher-dimensional period images](lean/QUOTIENT.md#periods-at-crossings-with-arbitrary-local-monodromy) | Proper extension of the period map on its maximal open at a coordinate boundary, algebraic period fibers and an explicit test at escaping points |
| [Dirichlet energy](lean/ENERGY.md#the-reciprocal-sign-for-the-whole-energy-infimum) | Weak subharmonicity of $-1/E$ for positive $C^1$ energy infima on moving punctured planes, without assuming harmonic minimizers exist |
| [Character covers](lean/ENERGY.md#the-character-cover-and-its-reduction) | A polynomial precision test for an integral character and its reduction to have the same stabilizer, under explicit degree, height and initial energy bounds |
| [Crossing divisors](lean/QUOTIENT.md#common-face-weights-at-arithmetic-levels) | Unconditional finite union when period rank equals generic orbit dimension under the stated boundary condition on the original variation. |
| [Bounded integral Hodge classes](lean/QUOTIENT.md#bounded-classes-at-arbitrary-crossings) | Finiteness near crossings with arbitrary face weights, closed transported loci on bases with crossing presentations, and the full-rank conclusion at these bases |
| [Finite-order jet criterion](lean/ZilberPink/HorizontalJetConclusion.lean) | The general conditional implication using finite-order measurements for orbit drops. Arithmetic realization, height and escape estimates, and residual higher-dimensional geometry are hypotheses. |
| [Arithmetic curves](lean/TRACE.md#arithmetic-packets-at-a-fixed-algebraic-parameter) | Construction of two embedding packets and their algebraic kernel covers from a hypothetical infinite trace orbit. The Hodge comparison needed to rule them out is open. |
| [Trace](lean/TRACE.md), [descent](lean/DESCENT.md) and [realization](lean/REALIZATION.md) | Filtered comparison and realization on products of dominant targets, reducing the remaining test to one moving subsystem |
| [Complex parameters](lean/PARAMETERS.md#propagation-at-a-generic-complex-parameter) | Nearby separated parameters and finite orbit given an analytic locus, arithmetic leaf germs, approaching twists and finite orbit in the separated case |
| [Powers](lean/POWERS.md), [heights](lean/HEIGHT.md), [jets](lean/JETS.md) and [sectors](lean/SECTORS.md) | Conditional arithmetic estimates and the deductions from them |

The [axiom audit](lean/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. It checks every project declaration. The workflow also replays the safe, nonpartial declarations in the import closure in a fresh kernel. **An axiom audit does not discharge theorem hypotheses.**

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
