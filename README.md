# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- [Global counting](lean/docs/GLOBAL-COUNTS.md) bounds the total degree of optimal subvarieties with bounded projector denominator.
- [Joint Legendre systems](lean/docs/MODULAR-SECTIONS.md) have finitely many strict defect drops on a class of $d$-dimensional inputs in $k$ slots defined by powers of rational linear forms. The projector denominator bound holds wherever the Hodge orbit dimension is at most $k-d$.
- [Tensor comparison](lean/docs/ADELIC-SPECTRUM.md) reduces existence of a minimal modular plane to the failure of [one comparison over the rationals](lean/docs/ADELIC-SPECTRUM.md#one-comparison-on-four-legs). That failure remains unproved in Lean here.
- On such a plane, [Appendix A](lean/docs/MATRIX-VOLUMES.md) compares padded midpoint distances at two sampled places under arithmetic, layout, gate and probability bounds. Specified dyadic gates also give a tangent lower bound at one place.
- For [products of wire presentations](lean/docs/MATRIX-VOLUMES.md#distances-with-changing-spectators), the two orders of imposing equations give the same quotient point. Under explicit bounds on four spectator layouts, their squared midpoint distance adds to that of the main factors. Agreement of this correction across places remains open.

### What remains open

The counting argument needs two estimates on [isolated optimal points of fully moving systems](lean/docs/MOVING-POINTS.md#which-systems-remain). Conjugation must preserve a strict defect drop, and the projector denominator must grow at most polynomially in the field degree. The [scope guide](lean/SCOPE.md) compares the Lean results with each section of the manuscript.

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
