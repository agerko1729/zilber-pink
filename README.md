# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) gives a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on smooth irreducible quasi-projective complex varieties. The [Lean statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- **Global counting.** For a fixed variation and closed input, the [optimal subvarieties](lean/docs/GLOBAL-COUNTS.md) of Lie projector denominator at most $H$ form a finite set. Even the sum of their geometric degrees is $O_\varepsilon(H^\varepsilon)$ for every $\varepsilon>0$. This includes points approaching the boundary. No uniform denominator bound is known here.
- **Field automorphisms.** Over one finitely generated field, [period and monodromy orbit dimensions](lean/docs/CONJUGATION.md) are invariant on every subvariety. For sums of pullbacks of systems that fill their Hodge domains, with arbitrary stationary summands, the full Hodge orbit dimension is invariant too.
- **Open arithmetic conditions.** A [polynomial denominator bound](lean/docs/GLOBAL-COUNTS.md#two-open-arithmetic-tests) in the field degree of optimal points would settle finiteness in those classes. For the [remaining variations](lean/docs/CONJUGATION.md#what-remains) a strict defect drop must also survive conjugation.
- **Positive period dimension.** Under the formal level and properness hypotheses, for rationally simple monodromy the [positive-period atypical locus](lean/docs/GEOMETRIC.md#when-the-periods-move) is non-dense.
- **A modular example.** On an irreducible closed subvariety of a Legendre triple with source defect at most two, $j_1+j_2^2+j_3^4=c$ implies finiteness of all source-optimal subvarieties, for any complex $c$. See [sums of powers](lean/docs/MODULAR-INDICES.md#sums-of-powers) for the general statement and pullbacks.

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
