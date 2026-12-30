# Zilber–Pink for integral variations of pure Hodge structure

**The general conjecture remains unproved here.** The [manuscript](integral-zilber-pink.pdf) is conditional and unrefereed. The Lean library proves a counting theorem, reductions and [special cases](lean/THEOREM.md#unconditional-instances).

[Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) asks whether there are only finitely many maximal atypical special subvarieties. The [Lean statement](lean/ZilberPink/PureVariations/Statement.lean) treats one polarizable integral variation of pure Hodge structure on a smooth irreducible complex quasi-projective variety. It assumes a proper period map at a [specified arithmetic level](lean/docs/CLASSICAL.md) and includes period dimension zero and the singularity clause.

## Lean formalization

[Check the statement on its own](lean/README.md#run-the-checks) · [Theorems and hypotheses](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### Checked results

In positive rank, every maximal atypical member under these hypotheses has a line in the fourth tensor power of a reference fiber that passes the [numerical or singularity test](lean/docs/GLOBAL-COUNTS.md#counting-with-a-single-tensor-line). Count only members for which such a line has an integral generator of polarization length at most $H$. Their total degree is $O(H^\varepsilon)$ for every $\varepsilon>0$. This still allows infinitely many members as $H$ grows.

### What remains open

[Lean proves](lean/ZilberPink/PureVariations/Conjecture.lean) that the conjecture is equivalent to a [uniform arithmetic estimate](lean/THEOREM.md#one-open-estimate-on-selected-conjugates) for a restricted class of weight-zero variations. For each point of strict defect drop, one must find witnesses at selected distinct conjugates with lengths bounded polynomially in the number selected. The polynomial may depend on the base, variation and reference point. We lack this bound.

## Dependencies of the manuscript

[PDF](integral-zilber-pink.pdf) · [LaTeX](main.tex) · [Source ZIP](arxiv-source.zip) · [Review](REVIEW.md) · [What Lean covers](lean/SCOPE.md#the-manuscript-section-by-section)

Theorem 1.1 assumes comparison results from [three OpenAI preprints](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The proposed extensions in Lemmas 2.2 and 5.4 require independent verification. Lean has yet to establish these steps or the compatible Betti, de Rham and étale construction in Proposition 7.1. No priority or effectivity is claimed.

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
