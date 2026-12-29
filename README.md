# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture is unproved here.** The [manuscript](integral-zilber-pink.pdf) is conditional and unrefereed. Lean proves a counting theorem, reductions and special cases.

[Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) asks whether there are only finitely many maximal atypical special subvarieties. The [Lean statement](lean/ZilberPink/PureVariations/Conjecture.lean) uses a proper period map at a neat finite-index integral level in the real identity component. It includes period dimension zero and the singularity clause.

## Lean formalization

[Theorems and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

[For a classical variation](lean/docs/CLASSICAL.md), fix the action of the level on one fiber. The atypical family is then independent of the embedding, lattice frames and polarization. [Rational Hodge tensors](lean/docs/HODGE-CLASSES.md) recover the Mumford–Tate group and characterize special subvarieties.

The first two results concern maximal atypical members at domain levels containing monodromy.

- [Counting by tensor length](lean/docs/GLOBAL-COUNTS.md#counting-with-tensors-of-unrestricted-order). Members with a separating fourth-order line of length at most $H$ have total degree $O(H^\varepsilon)$ for every $\varepsilon>0$. In positive rank, properness ensures that each member has a separating line in $V^{\otimes 4}$.
- [Prescribed images](lean/docs/GEOMETRIC.md#finiteness-with-prescribed-images). For two regular pullbacks of the same pure weight whose sum has a proper period map, only finitely many members have a given pair of image closures.
- [Galois actions at algebraic points](lean/docs/TERNARY.md#comparison-with-the-point-group). On a line with algebraic punctures, suppose each complex simple monodromy ideal is three-dimensional and defined over $\mathbb Q$. With compatible block forms, the principal 2-adic sections over the comparison fields fix all integral Hodge tensors of the moving adjoint at a point or pair.
- [Finiteness of optima in rank four](lean/docs/MONODROMY.md#rank-four) holds if a finite-index subgroup of monodromy preserves a split rational orthogonal form or a nonzero proper rational subspace. See also [modular curves and further cases](lean/THEOREM.md#unconditional-instances).

### What remains open

[Lean proves equivalence](lean/ZilberPink/PureVariations/Conjecture.lean) of the classical conjecture with [one arithmetic estimate](lean/THEOREM.md#one-open-estimate-on-selected-conjugates). On certain moving bases, each isolated defect drop needs fourth-order witnesses at selected distinct conjugates. Their lengths must grow at most polynomially in the number selected, uniformly for a fixed base and variation.

The estimate is unproved. The [comparison](lean/SCOPE.md#classical-variations-and-limits-of-the-comparison) covers individual variations of one pure weight on smooth irreducible classical complex quasi-projective varieties.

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
