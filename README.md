# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general case remains unproved.** Lean proves that the [proper-map conjecture](lean/ZilberPink/BKUStatement.lean) is [equivalent to two geometric assertions](lean/docs/LEVELS.md). The first is Zilber–Pink when every generic adjoint Hodge degree lies between −2 and 2. The second is algebraicity of the entire strict Hodge locus when each nonzero rationally simple monodromy ideal has level at least three. Both remain open here, as does the [equivalent uniform denominator bound](lean/ZilberPink/BKUMain.lean).

[Mathematical status and open estimate](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Theorem types](lean/CheckBKU.lean) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### What Lean proves

For the following variations on a punctured complex line, Lean proves that there are only finitely many maximal atypical subvarieties and that the atypical locus is a proper subset of the base. The result includes the singularity clause and assumes a proper period map at the chosen arithmetic level.

- [Sums of elliptic variations](lean/docs/RATIONAL-CURVES.md#elliptic-variations-on-a-punctured-line), with arbitrary punctures and constant summands.
- [Variations of any rank and pure weight](lean/docs/RATIONAL-CURVES.md#variations-of-arbitrary-rank), at the neat levels of the conjecture, provided each simple complex ideal of the moving Lie algebra is defined over the rationals and has dimension three.
- [Sums in a single pure weight](lean/docs/RATIONAL-CURVES.md#sums-with-one-dimensional-moving-domains) at neat levels, if each moving summand contributes at most one monodromy orbit dimension. The lattice ranks and the dimension of the joint Hodge domain are unrestricted.

In the last two cases, unipotent generators of monodromy can replace neatness. All three cases extend to [unirational bases of period dimension at most one](lean/docs/RATIONAL-CURVES.md#higher-dimensional-bases). The proof uses a [finiteness theorem for complex rational functions satisfying two modular conditions](lean/docs/RATIONAL-CURVES.md#the-parameter-theorem). For lists of weight zero with split rank-three moving summands on a punctured line, [the uniform projector bound holds](lean/docs/RATIONAL-CURVES.md#weight-zero-and-the-open-estimate), including a [nonempty four-factor example](lean/docs/RATIONAL-CURVES.md#a-nonempty-four-factor-test).

For an arbitrary variation on a punctured line at the levels of the conjecture, [the remaining finiteness tests involve at most three systems](lean/docs/COUNTING.md#what-remains-on-a-punctured-line). These tests are open.

In any dimension, Lean proves that [horizontal rank loss bounds the codimension of a special subvariety in the base](lean/docs/LEVELS.md#consequences-for-a-fixed-variation). The same guide explains the additional conditions for passing to period dimensions and a finiteness result for certain period surfaces.

For general variations, Lean gives a [subpower count on curves](lean/docs/COUNTING.md) and [finiteness of special subvarieties below each fixed full projector denominator or intrinsic height cutoff](lean/docs/PROJECTOR-HEIGHT.md). It also [refutes a stronger arithmetic premise](lean/docs/ARITHMETIC.md#two-counterexamples).

## Dependencies of the manuscript

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority.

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
