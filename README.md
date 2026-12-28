# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved in this repository.** The [manuscript](integral-zilber-pink.pdf) proposes a conditional, unrefereed argument. The [Lean library](lean/README.md) proves reductions and special cases.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). The [Lean statement](lean/ZilberPink/BKUStatement.lean) asks for finiteness of the maximal atypical special subvarieties. It assumes a proper period map at a connected neat integral level. It includes special subvarieties of period dimension zero and the singularity test on the period image. The [comparison](lean/SCOPE.md#comparison-still-needed) between the coordinate model and the usual category of variations also remains open.

## Lean formalization

[Theorem and open hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

- [Independence from the presentation](lean/docs/SHEAVES.md#independence-from-the-lattice-presentation) holds under filtered integral sheaf isomorphisms at conjugate levels and regular isomorphisms of the coordinate base. Both preserve the family of maximal atypical members.
- [Global counting](lean/docs/GLOBAL-COUNTS.md#counting-with-a-single-tensor-line) covers **both** clauses of atypicality. For a proper period map, every maximal member admits a separating integral tensor line within one common bound on the two tensor indices. Members admitting such a line of length at most $H$ have total degree $O(H^\varepsilon)$ for every $\varepsilon>0$. No uniform length bound is proved. See the [comparison with Urbanik](lean/docs/GLOBAL-COUNTS.md#relation-to-previous-work).
- [Finiteness without a cutoff](lean/docs/GEOMETRIC.md#centralizers-and-relative-orbit-dimensions) holds for subfamilies defined by a monodromy centralizer or the relative orbit dimension of a pair. The centralizer test cannot settle the numerical case at period dimension zero on a base of positive period dimension.
- In a [modular power of any dimension](lean/docs/DENOMINATORS.md#a-common-cusp-in-any-modular-power), an irreducible curve with $j_i=x+c_i+o(1/|x|)$ for distinct rational $c_i$ as $|x|\to\infty$ at one cusp has only finitely many points losing at least two non-CM isogeny classes. For [three coordinates](lean/docs/DENOMINATORS.md#two-poles-with-unrestricted-third-coordinate), a torsion power ratio at two poles suffices for finite optima on the Legendre lifts. Both criteria apply to proper period maps with the specified modular ranks.
- [Other proved cases](lean/THEOREM.md#unconditional-instances) include curves with specified local monodromy and curves in $Y(1)^3$ with two poles and a CM limit. See [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3) for the latter boundary case on Hodge-generic curves over $\overline{\mathbb Q}$.

### What remains open

One [open estimate on selected conjugates](lean/THEOREM.md#one-open-estimate-on-selected-conjugates) would suffice. On certain smooth bases where all strict defect drops are points, select a nonempty finite set of distinct conjugates with short tensor lines witnessing a drop. If the orbit is infinite, include the original point. The length bound grows polynomially in the number selected. Lean proves equivalence with the conjecture, leaving this arithmetic estimate open.

An [alternative criterion](lean/docs/ISOLATION.md#residual-estimates) separates rank under conjugation from denominator growth with field degree. Lean reduces the denominator bound to individual factors and certain pairs. If each complex simple monodromy ideal has dimension three and is defined over $\mathbb Q$, a [closed-fiber realization](lean/docs/REALIZATION.md#realization-on-a-closed-fiber) reduces the conjecture in that class to [one test on algebraic points](lean/docs/TERNARY.md#bases-of-any-period-dimension).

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
