# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- [Global counting](lean/docs/GLOBAL-COUNTS.md) and [reduction to isolated points](lean/THEOREM.md#the-route-through-the-counting-theorem) make the formal conjecture equivalent to the two assertions below.
- [Two commuting transvections with independent increments](lean/docs/MONODROMY.md#finiteness-from-transvections) give finiteness when the monodromy Lie algebra has dimension at most seven. On a punctured line, [at most three nonidentity meridians per simple ideal](lean/docs/MONODROMY.md#three-places-per-simple-ideal) suffice if the meridian returns are unipotent and each ideal has dimension at most seven. Include infinity. [See other proved cases](lean/THEOREM.md#unconditional-instances).
- The [entire 2-adic trace function has finite orbit](lean/docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) on a marked punctured line if every simple monodromy ideal is rational and three-dimensional. This covers ranks up to three. [Transport between generic fibers](lean/docs/TUBES.md#arithmetic-transport-over-one-number-field) works in arbitrary rank.
- On [arithmetic covering curves](lean/docs/COVERS.md#arithmetic-actions-in-the-original-integral-lattice) the same ideal condition gives finite orbit. Finite orbit gives an integral arithmetic action on the moving adjoint and a comparison with **generic** Hodge tensors.

### What remains open

For [the isolated optimal points in the reduction](lean/docs/MOVING-POINTS.md#which-systems-remain), prove both of the following uniformly in the point.

1. Conjugation preserves the strict defect drop after fixing finitely many coefficients.
2. Over each fixed finitely generated field $K\subset\mathbb C$, the denominator of the Hodge Lie projector is polynomially bounded in the joint degree of the chart coordinates over $K$ whenever that degree is finite. The polynomial may depend on $K$.

The [trace tests](lean/docs/TUBES.md#what-remains-for-the-full-trace-action) and the [comparison with Hodge tensors at individual points](lean/SCOPE.md#the-manuscript-section-by-section) remain open in general.

## Dependencies of the manuscript

[PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and verification questions](REVIEW.md)

Theorem 1.1 assumes comparison results from [three OpenAI preprints](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The trace comparison in Lemma 2.2 and filtered descent test in Lemma 5.4 are proposed extensions requiring independent verification. Lean does not establish these steps or the construction on the total space in Proposition 7.1. No priority or effectivity is claimed.

## Reading the manuscript

§1 states the conjecture. Appendix B identifies the main sources. §§2–7 propose a construction of an arithmetic system containing the Lie algebra of connected monodromy upon restriction. For the finiteness argument in §§8–9, start with the inclusion in Proposition 7.1 and the comparison hypothesis of Theorem 8.1.

## Building the manuscript

The ZIP contains the same standalone `main.tex`, including the bibliography. To compile with TeX Live, run

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF uses Tectonic 0.17.0 and XeTeX. Page breaks may vary.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
