# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture is unproved in this repository.** Lean proves equivalence with an [open estimate for complex inputs and points](lean/docs/ORDERS.md#the-missing-arithmetic-bound). For each eligible input and list of moving factors, bound a trace discriminant uniformly over the isolated exceptional points. It suffices to bound it for one pair exhibiting an orbit drop at each point. The pair may vary. The [projector formulation](lean/docs/ISOLATION.md) is also equivalent.

[Exact statement and open problems](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Inspect types and axioms](lean/CheckBKU.lean) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### What Lean proves

| Result | Scope |
| --- | --- |
| [Period graphs and optimal points](lean/docs/PERIOD-GRAPHS.md) | The algebraic closure of an immersed period-graph germ has dimension at least the germ dimension plus the monodromy-orbit dimension on the projected locus. On compact sets in one marking, only finitely many points optimal for source defect in a fixed input have their full Lie projectors in a fixed algebraic curve family. For a fixed surface family the count up to denominator $H$ is $O(H^\varepsilon)$ for each $\varepsilon>0$. |
| [Finiteness at bounded discriminant](lean/docs/ORDERS.md) | In any rank, a fixed cutoff on the generic discriminant gives finiteness for special subvarieties and for optima in any fixed closed input. The union across variations of fixed rank on the same base is finite if Lie monodromy is full on their endomorphism systems. |
| [Atypical correspondences](lean/docs/CORRESPONDENCES.md) | For the external sum of two same-weight systems on smooth complex curves, only finitely many atypical subvarieties dominate both curves. |
| [Fields of definition](lean/docs/TERNARY.md) | When each simple complex monodromy ideal is individually rational and three-dimensional, every special subvariety is defined over the algebraic closure of one finitely generated field. On an arithmetic base of period dimension at most one, only finitely many atypical members fail to descend to $\overline{\mathbb Q}$. |
| [Finiteness on the three-punctured sphere](lean/docs/TERNARY.md#a-proved-case-on-the-three-punctured-sphere) | The proper-map conjecture holds for the rational ternary ideals above if loops preserve each ideal and its polarization has a nonzero rational null vector. No neatness or rank bound is needed. |
| [Finiteness with elliptic comparisons](lean/docs/DENOMINATORS.md) | Cases include [elliptic sums on punctured lines](lean/docs/RATIONAL-CURVES.md), at most two rational ternary moving ideals with rational null vectors, and modular triples with [one](lean/docs/DENOMINATORS.md#one-boundary-point-of-a-curve-in-a-legendre-product) or [two](lean/docs/DENOMINATORS.md#two-divergent-invariants-on-a-modular-triple) divergent invariants under specified limit conditions. |
| [Filtered Lie connections](lean/docs/SECTIONS.md#from-one-germ-to-a-finite-zariski-cover) | For the moving adjoint on a principal affine open with zero flat ideal, finite Zariski descent from a suitable arithmetic germ and regularity along meromorphic arcs. The germ and the comparison preserving rationality of the point Lie space exist for the ternary ideals above on arithmetic principal opens. |

The actual-image results include the singularity condition and require properness at the chosen level. The [remaining point estimate on the three-punctured sphere](lean/docs/TERNARY.md#arithmetic-bases-of-period-dimension-at-most-one) is equivalent to optimal finiteness for individually rational ternary ideals, including permuted ones, on all arithmetic bases of period dimension at most one.

## Dependencies of the manuscript

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority. The proposed construction in Proposition 7.1 is also outside the Lean proof.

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
