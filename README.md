# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- [Global counting](lean/docs/GLOBAL-COUNTS.md) bounds the total degree of optimal subvarieties with bounded projector denominator. [Removing fixed summands](lean/docs/MOVING-POINTS.md) reduces the two remaining arithmetic tests to isolated points on fully moving systems.
- [Joint Legendre systems](lean/docs/MODULAR-SECTIONS.md) have finitely many strict defect drops on a class of $d$-dimensional inputs in $k$ slots defined by powers of rational linear forms. The projector denominator bound holds wherever the Hodge orbit dimension is at most $k-d$.
- [Spectral comparison](lean/docs/ADELIC-SPECTRUM.md) characterizes the blocked tensor order over number fields. Compatible prices on a finite metric space extend to a complete CAT(0) space. Their existence on the Euclidean plane is equivalent to [failure of one comparison between two explicit tensors](lean/docs/ADELIC-SPECTRUM.md#one-comparison-on-four-legs). That failure remains unproved.

### What remains open

For the [remaining systems](lean/docs/MOVING-POINTS.md#which-systems-remain) the counting strategy still needs a polynomial bound on projector denominators in the field degree of optimal points and preservation of a strict defect drop under conjugation. The [scope guide](lean/SCOPE.md) compares the Lean results with each section of the manuscript.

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
