# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general case remains unproved.** Lean proves that the [proper-map conjecture](lean/ZilberPink/BKUStatement.lean) is [equivalent to two geometric assertions](lean/docs/LEVELS.md). The first is Zilber–Pink when every generic adjoint Hodge degree lies between −2 and 2. The second is algebraicity of the entire strict Hodge locus when each nonzero rationally simple monodromy ideal has level at least three. Both remain open here, as does the [equivalent uniform denominator bound](lean/ZilberPink/BKUMain.lean).

[Mathematical status and open estimate](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Theorem types](lean/CheckBKU.lean) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### What Lean proves

| Scope | Result |
| --- | --- |
| [Punctured complex lines and unirational bases with period dimension at most one](lean/docs/RATIONAL-CURVES.md) | For three classes including elliptic sums with fixed parts, the maximal atypical subvarieties are finite in number and their union is a proper subset. This assumes a proper period map at the chosen arithmetic level. |
| [Divisors on unirational bases](lean/docs/SECTIONS.md#finiteness-without-a-cutoff) | For these classes, there are finitely many atypical divisors if the period map is proper at a domain level containing monodromy. When the period image has dimension two, all positive-period atypical members are finite in number. |
| [Arbitrary smooth bases](lean/docs/SECTIONS.md#counting-divisors) | A bound of $O(H^\varepsilon)$ for divisors losing at least two Hodge orbit dimensions, under a denominator or intrinsic height cutoff $H$. With a proper period map at a domain level it covers all atypical divisors. |
| [A curve through any given point](lean/docs/SECTIONS.md#curves-through-a-prescribed-point) | One curve preserves the marked generic Mumford–Tate group and the algebraic monodromy Lie algebra of every variation up to a chosen rank. On a principal open there is a uniform polynomial arc and a [finite test on derivatives](lean/docs/SECTIONS.md#principal-opens). |
| [Lie projectors at arbitrary complex points](lean/docs/FIELD.md#projectors-at-arbitrary-centers) | On principal affine opens over the algebraic numbers, the transported point projector has regular coordinates over the algebraic numbers in one local frame on the germ of the point’s arithmetic envelope. This covers sums of moving weight-zero rank-three systems and moving adjoints with rational three-dimensional simple ideals each preserved by monodromy. The [Legendre square](lean/docs/FIELD.md#an-orbit-drop-on-the-legendre-square) illustrates a drop in orbit dimension. |
| [Descent on one curve](lean/docs/SECTIONS.md#comparing-the-jets-at-different-points) | For a moving adjoint on a principal affine open, an arithmetic connection on one selected curve gives comparison of the flag derivatives and Lie bracket across the base. If the flat ideal vanishes, the converse holds. The center and punctures on the curve must be algebraic. |

The other two classes in the first row are [variations with rational three-dimensional moving simple ideals](lean/docs/RATIONAL-CURVES.md#variations-of-arbitrary-rank) and [sums with one-dimensional moving domains](lean/docs/RATIONAL-CURVES.md#sums-with-one-dimensional-moving-domains). The [monodromy hypotheses](lean/docs/SECTIONS.md#finiteness-without-a-cutoff) apply to the moving system and the joint sum, respectively.

**The missing height bound matters even on surfaces.** For these unirational cases with period dimension two, the remaining maximal members have period dimension zero and source codimension two. On a surface they are points. The [general estimate](lean/docs/PROJECTOR-HEIGHT.md) gives finiteness below each fixed cutoff. It supplies no bound valid at all those points.

[Horizontal codimension and period fibers](lean/docs/LEVELS.md#consequences-for-a-fixed-variation) · [Remaining curve tests](lean/docs/COUNTING.md#what-remains-on-a-punctured-line) · [Counterexamples to a stronger arithmetic premise](lean/docs/ARITHMETIC.md#two-counterexamples)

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
