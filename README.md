# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture is open in this repository.** Lean proves an [equivalence](lean/ZilberPink/Isolation/Theorem.lean) between the [proper-map conjecture](lean/ZilberPink/BKUStatement.lean) and a uniform bound at isolated exceptional points. For each fixed list of moving factors and each eligible input, one denominator bound must work at every such point. The [pair of factors and the rational projector witnessing the drop](lean/docs/ISOLATION.md#the-isolated-point-estimate) may depend on the point. We have no proof of that estimate in general.

[Status of the theorem](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Inspect the Lean statements](lean/CheckBKU.lean) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### What Lean proves

| Result | Scope |
| --- | --- |
| [Reduction to isolated points](lean/docs/ISOLATION.md) | Smaller lists suffice at each Hodge level. [Period bounds on projections](lean/docs/ISOLATION.md#projections-of-maximal-drops) give finiteness cases in period dimension two. For a fixed variation, finitely many sections represent all special subvarieties by distinct points of the same orbit dimension and intrinsic height. |
| [Finiteness in moving orbit dimension at most two](lean/docs/DENOMINATORS.md#moving-orbit-dimension-at-most-two) | The proper-map conclusion holds for rational ternary moving ideals with rational null vectors and total Lie dimension at most six. The fixed contribution is unrestricted. |
| [Finiteness on curves](lean/docs/RATIONAL-CURVES.md) | Elliptic sums on punctured lines and [curves in a product of three Legendre parameter lines with one suitable boundary point](lean/docs/DENOMINATORS.md#one-boundary-point-of-a-curve-in-a-legendre-product). The [variation theorem](lean/docs/DENOMINATORS.md#variations-on-higher-dimensional-bases) allows bases of any dimension when the elliptic comparison has period dimension at most one and passes the projection tests. |
| [Arithmetic bound](lean/docs/DENOMINATORS.md) | For split ternary systems the generic Lie projector denominator grows at most polynomially in the cost of defining an arithmetic input. Under stronger monodromy hypotheses one may use the arithmetic envelope of a complex input. |
| [Descent of the filtered Lie connection](lean/docs/SECTIONS.md#from-one-germ-to-a-finite-zariski-cover) | For the moving adjoint on a principal affine open with zero flat ideal, one arithmetic filtered Lie frame at one center gives a finite Zariski cover with arithmetic transitions. Existence holds, for example, for finite same-weight sums of rank-two variations over an algebraic principal open. [Every meromorphic arc has regular-singular pullback](lean/docs/SECTIONS.md#regular-singularity-along-meromorphic-arcs). |

The comparison of complex fibers still needs an [arithmetic test in the integral markings](lean/docs/SECTIONS.md#what-is-needed-in-the-betti-marking). On curves, if the test holds at the conjugates of exceptional points, finiteness reduces to a polynomial bound in the degree of the parameter tuple.

See also [local monodromy and the obstruction at neat levels](lean/docs/MONODROMY.md#quadratic-peripheral-monodromy) and [divisors and pointed curves](lean/docs/SECTIONS.md).

Even on a surface of period dimension two, the maximal atypical points may require a height bound beyond these results. [Finiteness below each cutoff](lean/docs/PROJECTOR-HEIGHT.md) leaves that question open.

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
