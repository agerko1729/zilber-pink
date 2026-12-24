# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture is unproved in this repository.** The [formal statement](lean/ZilberPink/BKUStatement.lean) assumes a proper period map at a connected neat integral level. Lean proves it equivalent to an [open estimate for complex inputs and points](lean/docs/ORDERS.md#the-missing-arithmetic-bound). For each eligible input and list of moving factors, bound a trace discriminant uniformly over the isolated exceptional points. It suffices to bound it for one pair exhibiting an orbit drop at each point. The pair may vary. The [projector formulation](lean/docs/ISOLATION.md) is also equivalent.

[Exact statement and open problems](lean/THEOREM.md) · [Proofs by topic](lean/docs/README.md) · [Inspect types and axioms](lean/CheckBKU.lean) · [Build and audit](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

### What Lean proves

- **[André–Oort](lean/docs/ANDRE-OORT.md) and [modular Mordell–Lang](lean/docs/MODULAR-ORBITS.md).** In powers of the Legendre parameter line, Lean characterizes the irreducible closed sets with dense simultaneous CM points. It also treats any finite collection of prescribed elliptic isogeny classes alongside the CM points. The prescribed parameters can be any members of $\mathbb C\setminus\{0,1\}$.
- **[A Zilber–Pink case](lean/ZilberPink/ModularOrbits/Pullbacks.lean).** For a regular pullback of a Legendre power, delete the constant coordinates of the image closure. If the generic Hodge orbit dimension there exceeds the dimension of the projected closure by at most one, all period-optimal members are finite in number. At a domain level containing monodromy, the full atypical-locus conclusion holds if the period map is proper and each component over the singular locus of its image has period dimension zero.
- **[Counting for general variations](lean/docs/COMPACT-COUNTS.md).** Fix an input and a compact subset of the base. For every $\varepsilon>0$ there are $O(H^\varepsilon)$ source-optimal members contained entirely in that subset whose full Hodge Lie projector has denominator at most $H$. This estimate gives no uniform cutoff on the denominator.
- **[Arithmetic finiteness](lean/docs/COMPACT-COUNTS.md#bounded-weil-height-on-complex-bases).** For elliptic sums on complex bases, optimal points are finite at bounded logarithmic Weil height of the algebraic base point or of the algebraic modular invariants. The [Legendre results](lean/docs/MODULAR-ORBITS.md) also allow invariant heights growing as a small power of joint degree.

Other results cover [bounded discriminants](lean/docs/ORDERS.md), [correspondences between curves](lean/docs/CORRESPONDENCES.md), [ternary monodromy ideals](lean/docs/TERNARY.md), [elliptic comparisons](lean/docs/DENOMINATORS.md) and [filtered Lie connections](lean/docs/SECTIONS.md).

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
