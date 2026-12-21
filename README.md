# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture is open in this repository.** Lean proves that the [proper-map formulation](lean/ZilberPink/BKUStatement.lean) is [equivalent](lean/ZilberPink/BKUMain.lean) to a uniform bound on the denominators of certain rational projectors. There is no proof of that bound for general complex parameters.

| Start here | What to check |
| --- | --- |
| [Mathematical status](lean/THEOREM.md) | Exact statement, open estimate and unconditional cases |
| [Theorem types](lean/CheckBKU.lean) | The hypotheses in Lean, including a stronger premise that Lean refutes |
| [Build instructions](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml) | Axiom audit and fresh kernel replay |
| [Guide by topic](lean/docs/README.md) | Proofs, examples, obstructions and links to manuscript sections |

Lean proves a [polynomial bound on the least elliptic match index](lean/docs/ELLIPTIC.md) and height comparison on powers of integral elliptic sums. The bound depends on arithmetic cost. A separate [comparison at one generic fiber](lean/docs/GENERIC.md) gives unconditional finiteness cases on complex bases.

Other proved cases include [low-rank and full-period cases](lean/ZilberPink/BKUCases.lean), [arithmetic descent at full period dimension, including critical points](lean/docs/TORI.md#full-period-dimension-in-arbitrary-rank) and [finiteness of the globally maximal atypical members dominant over both punctured lines at a proper period level](lean/ZilberPink/BKUProjected.lean). The [arithmetic counterexamples](lean/docs/ARITHMETIC.md#two-counterexamples) explain why a comparison for all stable systems cannot finish the proof.

## What the claim depends on

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority.

## Where to start

- §1 states the conjecture and explains the dependencies. Appendix B links each principal input to the cited source.
- §§2–7 construct an arithmetic system whose restriction contains the Lie algebra of connected monodromy. Proposition 7.1 states exactly which inclusion is needed.
- Readers interested in the finiteness deduction can start with Proposition 7.1 and the comparison hypothesis of Theorem 8.1, then read §§8–9. The last argument is in §9.3.

## Build

The ZIP contains the same standalone `main.tex` as this repository. The bibliography is inline. No other project files or shell escape are required. A TeX Live build command is

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF was built and checked with Tectonic 0.17.0 (XeTeX). Run `tectonic main.tex` to produce `main.pdf`. Page breaks may vary with the TeX distribution.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
