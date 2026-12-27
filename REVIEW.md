# Final review of the conditional proof proposal

18 December 2026 · Revision 8 reviewed · Clarification of §6 on 25 December 2026

This review records the assessment of the dated manuscript. For the current Lean results and unresolved hypotheses, see the [mathematical status](lean/THEOREM.md) and the [section-by-section comparison](lean/SCOPE.md#the-manuscript-section-by-section).

## Assessment

One final adversarial review used three automated readers of the same frozen revision. They covered §§2–4 and Appendix A, §§5–6, and §§1 and 7–9, respectively. A further check examined the links between those sections, the scope of the cited results and attribution. The review found no new blocking gap **under the stated comparison hypotheses**. It did not establish the correctness of the three comparison preprints or provide an independent human or formal verification of the proposed extensions.

The [manuscript](integral-zilber-pink.pdf) addresses [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) in the polarizable pure integral setting. Theorem 1.1 is conditional. There is no assertion for general mixed variations or effective bounds for the atypical locus.

The 25 December revision removes a claim in §6 and Appendix B about unbounded orbit sizes. For the integral trace in the marked family, [the Lean bound](lean/ZilberPink/ScalarOrbitFamily.lean) is uniform in the acting group once the rank and a finite generating alphabet of the fiber group are fixed. It bounds an orbit **if it is finite**. The passage from the curve groups to the full parameter group still requires a proof. This clarification leaves all hypotheses of Theorem 1.1 unchanged.

## What is assumed

The following links refer to the exact source revision used in the proof.

- [Adelic comparison for tensors and Hodge filtrations (ADC)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex) supplies the tensor and Hodge measurement results. [Theorem H.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13800-L13974) is the starting point for the trace argument.
- [Monodromy and algebraic relations among periods (MAP)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex) supplies the algebraic approximation and return estimates. The [full cover in §4.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1668-L1778) matters before restricting to a curve.
- [Effective Zilber–Pink for mixed Shimura varieties (EZP)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex) supplies [arithmetic specialization, Theorem 12.12](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L8436-L8527), and [comparison of sizes, Theorem 7.6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2862). The latter is applied to a fixed ambient list of triples in the ordinary ultrapower setting.

Appendix B gives a more detailed account of the inputs. The paper does not reprove their foundations.

## Where independent checking matters most

| Location | What to check |
| --- | --- |
| Lemma 2.2 and Appendix A | **Highest risk.** ADC H.1 uses Hodge data in both collections of embeddings and logarithmically many binary digits. The argument here uses only finite pointed data in one collection. Its entropy bound must survive a much larger digit range, including the cost of every lower digit. The Hodge comparison is made only on the short central range. |
| Theorem 3.3 and §7.1 | Fixed-boundary calculations pass to punctured surfaces by exhaustion. Only the low-energy portion projects injectively. Both the bound on the reduced orbit and control of the marked energy on the approximating curves are needed. There is no a priori bound on the full orbit from the energy estimate alone. |
| Proposition 4.1 | Specialization must remove inertia on a single integral model at every dyadic level. The purity argument needs an absolutely irreducible restriction and preservation of the residue field. |
| Lemmas 5.2 and 5.4 | The seed construction starts with Betti and étale data. The comparison must be done on input flags with constant step dimensions before taking the image whose rank jumps. Invoking a theorem that required a de Rham model at this stage would be circular. |
| Proposition 6.1 and Proposition 7.1 | Finiteness for the groups of the approximating curves does not by itself imply finiteness for the full parameter group. The proof uses an algebraic point in a local Hodge locus, restarts the differential equation and transfers the arithmetic action on the whole parameter space. Extension to the complex total space precedes arithmetic realization of its moving Lie algebra. |
| Theorem 8.1 and §9 | Descent of the optimal subvarieties on algebraic inputs precedes the size estimate. The argument in complex fibers uses joint Mumford–Tate groups. Fixed factors are handled through a fiber of the moving variation. The singularity test uses the reduced closure of the period image in the original quotient. |

These rows describe arguments offered in the manuscript that need verification. They are separate from the adopted preprint results.

## Attribution and changes in revision 8

- §1 distinguishes [Klingler's horizontal dimension](https://arxiv.org/abs/1711.09387) from the full domain dimension used here. It compares [Baldi–Urbanik's families](https://arxiv.org/abs/2406.16628v3), [Klingler–Tayou's reduction for geometric origin](https://arxiv.org/abs/2504.00865) and the scope of earlier Shimura results.
- §4 credits [Litt](https://arxiv.org/abs/1809.03524), [Klevdal–Patrikis](https://arxiv.org/abs/2303.03863v2), [Patrikis](https://arxiv.org/abs/2504.00305v2) and [the proof of EZP Proposition 6.8](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1929-L1971). §6 distinguishes the arithmetic orbit from [Litt’s result over a complex function field](https://arxiv.org/abs/2409.02234).
- §§5–6 distinguish two uses of the term *anchor* and separate the optional analyticity argument from the boundary estimate. The text credits [Simpson](https://arxiv.org/abs/alg-geom/9604005), [Engel–Tayou](https://arxiv.org/abs/2305.00943) and [Esnault–Kerz](https://arxiv.org/abs/2408.13910v5). The main extension argument uses Esnault–Kerz Theorem 1.1.
- §8 credits the [Habegger–Pila optimality criterion](https://arxiv.org/abs/1409.0771), [Barroero–Dill on changing the ground field](https://arxiv.org/abs/2103.07422v4), [Long–Le Blanc's argument at ordinary points](https://hexagonmath.org/2612.01663v1) and the use of EZP's fiber powers and size estimates. §1 now identifies the two different inputs for optimality in §9.3.

The title, abstract and main propositions make the assumptions more visible. No priority claim is made.

## Build check

The source ZIP contains one file. A clean XeTeX build reproduced the text and rendered pages of the distributed PDF. All 89 pages, 320 internal links, 44 source line references, 36 bibliography entries and the blank author metadata were checked. These checks concern the files and typesetting.

## Dependency reported after revision 8

The dependency check on 24 December 2026 covered [Goel's mixed Hodge preprint, version 2](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/cc69c446f1bc112a987a154cf6053c1bb8fb1c65/paper/mixed_hodge_zilber_pink_conjecture_v2.tex#L617-L644). It cites [this manuscript at revision dc0ebbe](https://github.com/agerko1729/zilber-pink/blob/dc0ebbe554a5ba8391db32e6bbbff91129b6cbc5/main.tex) for two inputs.

- Transport on the pointed spread has finite orbit on the rational local system of the connected monodromy Lie algebra, used before extending the adjoint in Proposition 7.1.
- After a finite cover, the moving adjoint on an algebraic base has a filtered regular singular connection over $\overline{\mathbb Q}$ and an arithmetic $2$-adic realization with the stated purity properties, using Propositions 4.1 and 5.1.

The mixed preprint therefore cannot independently certify these two inputs. Its [description of the Lean scope](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/cc69c446f1bc112a987a154cf6053c1bb8fb1c65/paper/mixed_hodge_zilber_pink_conjecture_v2.tex#L47) identifies explicit comparison and geometric assumptions. The proof here still lacks formal verification of the trace comparison of Lemma 2.2, the filtered arithmetic descent of Lemma 5.4 and the compatible Betti, filtered de Rham and étale construction in Proposition 7.1. See the [rational Hodge summand](lean/docs/REALIZATION.md#realization-on-a-closed-fiber) for the partial result when each complex simple monodromy Lie ideal is three-dimensional and individually defined over $\mathbb Q$. The [geometric reduction](lean/docs/GEOMETRIC.md#period-dimension-zero) in this library takes none of these claims as axioms and leaves the required non-density assertion unproved.
