# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) asks for finiteness of the maximal atypical special subvarieties. It assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

[Global counting](lean/docs/GLOBAL-COUNTS.md) and [reduction to isolated points](lean/THEOREM.md#the-route-through-the-counting-theorem) make the Lean conjecture equivalent to the two open assertions below. The [proved cases](lean/THEOREM.md#unconditional-instances) include finiteness from [two transvections](lean/docs/MONODROMY.md#finiteness-from-transvections) or [three places per simple ideal](lean/docs/MONODROMY.md#three-places-per-simple-ideal) under the indicated dimension and monodromy hypotheses.

On a complex curve in $Y(1)^3$ with [two poles and a limit with complex multiplication (CM)](lean/docs/DENOMINATORS.md#two-poles-and-a-cm-limit), suppose one point has three distinct non-CM isogeny classes. Then only finitely many points have at most one. No rate of approach to the boundary is required. See [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3) for the classical case.

On a punctured complex line, suppose each complex simple monodromy Lie ideal is individually defined over $\mathbb Q$ and has dimension three. Monodromy may permute the ideals.

| Result | Further hypotheses |
| --- | --- |
| [Finiteness of maximal atypical members](lean/docs/TERNARY.md#finiteness-from-meridian-powers) | Either of two local monodromy tests, a domain level containing monodromy and a proper period map. No test at infinity or neatness is required. |
| [Finite orbit of the full 2-adic trace](lean/docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) | None. See also the [result on arithmetic covering curves](lean/docs/COVERS.md#arithmetic-actions-in-the-original-integral-lattice). |
| [Arithmetic invariance of the Hodge Lie projector in one or two fibers](lean/docs/TERNARY.md#arithmetic-invariance-of-the-point-projector) | Algebraic punctures and marks. The result concerns the moving adjoint. Invariance alone gives no [denominator bound](lean/docs/TERNARY.md#arithmetic-bases-of-period-dimension-at-most-one). |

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
