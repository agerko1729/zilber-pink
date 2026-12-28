# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture is unproved here.** The [manuscript](integral-zilber-pink.pdf) is conditional and unrefereed. Lean proves a counting theorem, reductions and special cases.

[Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) asks whether there are only finitely many maximal atypical special subvarieties. The [Lean statement](lean/ZilberPink/BKUStatement.lean) uses a proper period map at a neat finite-index integral level in the real identity component. It allows period dimension zero and includes the singularity clause.

## Lean formalization

[Theorems and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- [Counting with a tensor line](lean/docs/GLOBAL-COUNTS.md#counting-with-a-single-tensor-line) covers both clauses of atypicality. For a proper period map every maximal member has a separating integral tensor line as a witness, with the two tensor indices bounded uniformly. Members with a witness of length at most $H$ have total degree $O(H^\varepsilon)$ for every $\varepsilon>0$. This still allows infinitely many members as $H$ grows. See the [comparison with Urbanik](lean/docs/GLOBAL-COUNTS.md#relation-to-previous-work).
- [Finiteness with no length bound](lean/docs/GEOMETRIC.md#centralizers-and-relative-orbit-dimensions) holds under additional conditions on monodromy or relative orbit dimensions.
- In [rank four](lean/docs/MONODROMY.md#rank-four), optima are finite in each closed subset if a finite-index subgroup of monodromy preserves a split rational orthogonal form or a nonzero proper rational subspace. For a proper period map at an arithmetic level containing monodromy there are finitely many maximal atypical members. Their union is closed and proper in the base.
- [Further cases](lean/THEOREM.md#unconditional-instances) include [curves in modular powers with prescribed expansions at one cusp](lean/docs/DENOMINATORS.md#a-common-cusp-in-any-modular-power) and [certain curves in $Y(1)^3$ with two poles](lean/docs/DENOMINATORS.md#two-poles-with-unrestricted-third-coordinate). For two poles and a CM limit on Hodge-generic curves over $\overline{\mathbb Q}$, see [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3).

### What remains open

[One arithmetic estimate](lean/THEOREM.md#one-open-estimate-on-selected-conjugates) would remove the cutoff. On certain smooth bases where all strict defect drops are points, each such point must admit a nonempty finite set of distinct conjugates with tensor lines witnessing a drop. Include the point itself when its orbit is infinite. The length bound must be polynomial in the size of the set and uniform on the base. [Lean proves equivalence](lean/ZilberPink/GlobalCounts/ConjugateLines.lean) with the conjecture in the coordinate model. The estimate remains open.

[Changes of lattice presentation or coordinates](lean/docs/SHEAVES.md#independence-from-the-lattice-presentation) preserve the maximal atypical family at corresponding levels. A [comparison with standard variations of Hodge structure](lean/SCOPE.md#comparison-still-needed) also remains open.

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
