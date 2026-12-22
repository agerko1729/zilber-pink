# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture is open in this repository.** Lean proves that the [proper-map formulation](lean/ZilberPink/BKUStatement.lean) is [equivalent](lean/ZilberPink/BKUMain.lean) to a uniform bound on the denominators of certain rational projectors. There is no proof of that bound for general complex parameters.

| Start here | What to check |
| --- | --- |
| [Mathematical status](lean/THEOREM.md) | Exact statement, open estimate and unconditional cases |
| [Curve counts](lean/docs/COUNTING.md) · [Heights and finiteness](lean/docs/PROJECTOR-HEIGHT.md) | Global counting estimates and what they leave open |
| [Theorem types](lean/CheckBKU.lean) | The hypotheses in Lean, including a stronger premise that Lean refutes |
| [Build instructions](lean/README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml) | Axiom audit and fresh kernel replay |
| [Guide by topic](lean/docs/README.md) | Proofs, examples, obstructions and links to manuscript sections |

### What Lean proves

* **[Period curves](lean/docs/COUNTING.md).** On the entire curve, count points where the Hodge orbit dimension drops by at least two and a rational projector of denominator at most $N$ certifies the drop. The count is $O_\varepsilon(N^\varepsilon)$ for every $\varepsilon>0$. With a proper period map and an admissible level, the same estimate counts **all** atypical subvarieties, including the singularity clause, by full projector denominator or intrinsic tensor height.
* **[Every base dimension](lean/docs/PROJECTOR-HEIGHT.md).** Intrinsic tensor height and the full projector denominator bound one another polynomially. Below each fixed cutoff there are only finitely many special subvarieties.
* **[Elliptic sums](lean/docs/COUNTING.md#elliptic-sums-on-curves).** On a smooth curve with a model stable over the algebraic numbers, a fixed sum of integral elliptic variations has only finitely many numerically atypical algebraic points with $h(x)\le C d(x)^k$, for any fixed $C,k$. Here $h$ is absolute logarithmic projective height and $d$ is the degree of the point. The degree is unrestricted.
* **[Polynomial modular invariants](lean/docs/COMMON-POLE.md).** Lean proves the uniform projector bound and finiteness of maximal atypical subvarieties for a class including all monic rational polynomials of positive degree in a common parameter, with arbitrary complex constants. The locus statement applies at admissible arithmetic levels with a proper period map. The guide also treats complex translations and curves with at most two varying invariants.

[Further cases and limitations](lean/THEOREM.md) include [counterexamples](lean/docs/ARITHMETIC.md#two-counterexamples) to a stronger arithmetic premise.

## Dependencies of the manuscript

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority.

## Reading the manuscript

- §1 states the conjecture and explains the dependencies. Appendix B links each principal input to the cited source.
- §§2–7 construct an arithmetic system whose restriction contains the Lie algebra of connected monodromy. Proposition 7.1 states exactly which inclusion is needed.
- Readers interested in the finiteness deduction can start with Proposition 7.1 and the comparison hypothesis of Theorem 8.1, then read §§8–9. The last argument is in §9.3.

## Building the manuscript

The ZIP contains the same standalone `main.tex` as this repository. The bibliography is inline. No other project files or shell escape are required. A TeX Live build command is

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF was built and checked with Tectonic 0.17.0 (XeTeX). Run `tectonic main.tex` to produce `main.pdf`. Page breaks may vary with the TeX distribution.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
