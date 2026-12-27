# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) asks for finiteness of the maximal atypical special subvarieties. It assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- For [a finite sum of variations of the same weight](lean/docs/PROJECTOR-HEIGHT.md#bounds-from-individual-factors-and-pairs), Lean bounds the full Hodge Lie projector denominator polynomially using individual factors and certain pairs. This gives a [count of optimal subvarieties](lean/docs/GLOBAL-COUNTS.md) under those smaller denominator cutoffs.
- If each complex simple ideal of the connected monodromy Lie algebra is three-dimensional and individually defined over $\mathbb Q$, the [moving adjoint is a rational Hodge summand on a closed fiber](lean/docs/REALIZATION.md#realization-on-a-closed-fiber). The construction uses a finite cover of a dense open. In this class the conjecture on complex bases reduces to [one open test on algebraic points](lean/docs/TERNARY.md#bases-of-any-period-dimension).
- [Finiteness cases](lean/THEOREM.md#unconditional-instances) include [curves with specified local monodromy](lean/docs/TERNARY.md#finiteness-from-meridian-powers) and [optimal subvarieties of curves in $Y(1)^3$ with two poles and a CM limit](lean/docs/DENOMINATORS.md#two-poles-and-a-cm-limit). For this boundary case on Hodge-generic curves over $\overline{\mathbb Q}$ see [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3).

### What remains open

In the [general reduction to isolated points](lean/docs/ISOLATION.md#two-arithmetic-estimates), two bounds would finish the Lean proof.

1. Limit the increase in Hodge orbit dimension under field automorphisms so the strict defect drop survives.
2. Bound the projector denominators of **every** relevant factor and pair polynomially in the field degree of the point.

See the [exact hypotheses in Lean](lean/ZilberPink/Isolation/PairEstimates.lean) and the [comparison with the manuscript](lean/SCOPE.md).

## Dependencies of the manuscript

[PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and verification questions](REVIEW.md)

Theorem 1.1 assumes comparison results from [three OpenAI preprints](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The trace comparison in Lemma 2.2 and filtered descent test in Lemma 5.4 are proposed extensions requiring independent verification. Lean does not establish these steps or the compatible Betti, de Rham and étale construction in Proposition 7.1. No priority or effectivity is claimed.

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
