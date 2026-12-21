# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture remains unproved in Lean.** The [formal statement](lean/ZilberPink/BKUStatement.lean) uses the codimension inequality of Baldi, Klingler and Ullmo and their convention of a proper period map. The singularity clause tests the entire period image of each special subvariety.

[Lean proves an equivalence](lean/ZilberPink/BKUMain.lean) with [one uniform denominator estimate](lean/FACTORS.md) on pairs of irreducible moving systems. That estimate is open. The version also requiring a dominant algebraic period image at every level needs a separate existence theorem.

**[Arithmetic descent for small Hodge domains](lean/TORI.md).** On any smooth stable model, every special subvariety descends to the algebraic numbers when the generic Hodge domain has dimension at most one. This extends to sums of one weight when each summand has period dimension equal to its generic Hodge domain dimension, at most one. For the class allowing additional period-zero terms, Zilber–Pink after all regular pullbacks is [equivalent to an open algebraic point test](lean/ZilberPink/BKUSmallRoute.lean). [Which summands matter for descent](lean/JOINT.md) explains the role of monodromy, a counterexample with a constant term and a sufficient finiteness criterion using one power.

**[Finiteness for dominant correspondences](lean/CORRESPONDENCES.md).** For external sums on two punctured affine lines, Lean proves finiteness of all atypical subvarieties dominant over both factors. On arbitrary finite products it proves finiteness for atypical divisors dominant over every factor. Both results include singular period images. On the surface, two point estimates give an exact criterion for the remaining members.

[Arithmetic closure contracts differences of Hodge orbit dimensions](lean/ENVELOPES.md). This unconditional theorem gives descent criteria and exact identities on powers. Assuming the algebraic-point estimate, a strict inequality on one power per system would settle the rational point problem. That inequality remains open.

**[Read the theorem and its hypotheses](lean/THEOREM.md)** · [Inspect the Lean types](lean/CheckBKU.lean) · [Build and replay](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

**[Correction to the arithmetic proof route](lean/ARITHMETIC.md)**. Lean refutes a former hypothesis requiring comparisons on every stable weight-zero system. The corrected route requires finiteness on powers, which passes from the moving part to the whole system. [Separate estimates on chosen systems](lean/ZilberPink/BKURelativeModels.lean) and [arithmetic connections on covering curves](lean/CONNECTIONS.md) give more precise sufficient conditions. Their general proofs are missing.

A [finite derivative test](lean/FIELD.md) detects loss of orbit dimension at one point relative to its arithmetic envelope, given an arithmetic chart. It uses one rational Lie projector in rank $r$ and orders strictly below $r^4$. It supplies no uniform denominator bound.

| Unconditional result | Scope |
| --- | --- |
| [Finiteness in the proper-map formulation](lean/ZilberPink/BKUCases.lean) | Lattice rank at most three, constant periods, generic Hodge domain of dimension at most one, or full period dimension |
| [Finiteness with fixed factors](lean/FACTORS.md#unconditional-finiteness-for-split-ternary-ideals) | Rational isotropic three-dimensional simple monodromy ideals and original generic orbit dimension at most two |
| [Algebraic period models](lean/MODULAR.md) | Every admissible arithmetic level in rank at most two, with empty atypical locus. Explicit ordered modular squares are also treated |
| [Finiteness for elliptic pairs](lean/ZilberPink/EllipticModularConclusion.lean) | Two elliptic systems on the same smooth complex base |
| [Finiteness in Legendre powers](lean/MODULAR.md#allowing-constant-coordinates) | Maximal special members with at most two constant coordinates in any closed input |
| [Finiteness with failure of descent](lean/ARITHMETIC.md#two-counterexamples) | A rank-twelve system satisfies the analytic conclusion on every regular pullback. One optimal point is transcendental and fails the interior comparison in every arithmetic chart. |
| [Bounded Hodge height](lean/HEIGHT.md#bounded-height-on-smooth-bases) | Optimal finiteness for each fixed height cutoff |

The [axiom audit](lean/Audit.lean) checks every project declaration and allows only `propext`, `Classical.choice` and `Quot.sound`. The workflow also replays the safe, nonpartial declarations in the import closure in a fresh kernel. **An axiom audit does not discharge theorem hypotheses.**

[Proofs and remaining obligations](lean/SCOPE.md) · [Traces](lean/TRACE.md) · [Energy](lean/ENERGY.md) · [Descent](lean/DESCENT.md) · [Arithmetic realization](lean/REALIZATION.md) · [Comparisons for optimal subvarieties](lean/COMPARISON.md)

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
