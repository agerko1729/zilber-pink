# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) gives a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on smooth irreducible quasi-projective complex varieties. The [Lean statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- **Full moving period dimension.** Under the level and properness hypotheses, [the atypical family is empty](lean/docs/MOVING-PERIODS.md#when-the-periods-fill-the-moving-orbit) when the period dimension equals the dimension of the connected monodromy orbit of Hodge flags. This includes the singularity test and allows arbitrary fixed factors.
- **Very general sections.** For rationally simple monodromy, [very general quadratic sections](lean/docs/MOVING-PERIODS.md#very-general-curves-and-fixed-summands) of dimension one have finitely many optima on each component if the ambient period dimension is at least two. Linear sections suffice from period dimension three. One may add any stationary summand of the same weight after choosing the section. [Higher-dimensional sections](lean/docs/MOVING-PERIODS.md#sections-of-arbitrary-dimension) have separate results for optima on a component and inside its subvarieties.
- **Global counting.** For each fixed variation and closed input, the sum of the geometric degrees of the [optimal subvarieties](lean/docs/GLOBAL-COUNTS.md) with Lie projector denominator at most $H$ is $O_\varepsilon(H^\varepsilon)$ for every $\varepsilon>0$.
- **Field automorphisms.** After fixing one finitely generated field, [period and monodromy orbit dimensions](lean/docs/CONJUGATION.md) are invariant on every subvariety. Invariance of the Hodge orbit dimension holds in [specific classes](lean/docs/MOVING-PERIODS.md#one-fiber-comparison-and-conjugation).
- **Positive period dimension.** For rationally simple monodromy, under the formal level and properness hypotheses, the [positive-period atypical locus](lean/docs/GEOMETRIC.md#when-the-periods-move) is non-dense.
- **Modular examples.** In a Legendre product, the section theorem [counts new isogeny classes](lean/docs/MOVING-PERIODS.md#isogeny-classes-on-a-legendre-power) relative to any finite reference list. Other cases include [certain power sums](lean/docs/MODULAR-INDICES.md#sums-of-powers), [curves with a prescribed pole](lean/docs/DENOMINATORS.md#one-boundary-point-of-a-curve-in-a-legendre-product) and [centered cubics](lean/docs/DENOMINATORS.md#a-family-with-no-single-pole).

### What remains open

The general counting argument needs a polynomial bound on the Lie projector denominator in the field degree of optimal points. For the remaining systems it also needs a strict drop in defect to persist under field automorphisms. See the [precise tests](lean/docs/GLOBAL-COUNTS.md#two-open-arithmetic-tests) and an [equivalent formulation using one fixed fiber](lean/docs/MOVING-PERIODS.md#an-equivalent-test-on-whole-smooth-bases). Both tests remain unproved in general.

## Dependencies of the manuscript

[PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and verification questions](REVIEW.md)

Theorem 1.1 assumes comparison results from [three OpenAI preprints](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The trace comparison in Lemma 2.2 and filtered descent test in Lemma 5.4 are proposed extensions requiring independent verification. Lean does not establish these steps or the construction on the total space in Proposition 7.1. No priority or effectivity is claimed.

## Reading the manuscript

§1 states the conjecture. Appendix B identifies the main sources. §§2–7 propose a construction of an arithmetic system containing the Lie algebra of connected monodromy upon restriction. For the finiteness argument in §§8–9, start with the inclusion in Proposition 7.1 and the comparison hypothesis of Theorem 8.1.

## Building the manuscript

The ZIP contains the same standalone `main.tex` as this repository. The bibliography is inline. No other project files or shell escape are required. A TeX Live build command is

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF was built and checked with Tectonic 0.17.0 (XeTeX). Run `tectonic main.tex` to produce `main.pdf`. Page breaks may vary with the TeX distribution.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
