# Integral lattices and analytic period spaces

Start with [IntegralZilberPink](ZilberPink/IntegralZilberPink.lean). The conjecture is a proposition. The proofs establish [equivalent statements and unconditional special cases](NONDENSITY.md). **The unrestricted proposition has no proof here.**

## The local system

A [StalkVariation](ZilberPink/StalkVariation.lean) uses a Mathlib sheaf of abelian groups on the classical point space of a complex projective model. Its lattice has finite free integral rank $r$. A marking consists of $r$ local sections forming a basis at every stalk of an open set. One such open is chosen at each point.

The [local system equivalence](ZilberPink/IntegralLocalSystem.lean) checks this description against the following condition. Locally, on **every** smaller open, sections are exactly locally constant functions to $\mathbb Z^r$ under additive identifications commuting with restriction. The proof works for disconnected opens. The [change matrices](ZilberPink/IntegralSheafOverlap.lean) are locally constant by equality of germs and finiteness of the basis.

Conversely, [a cocycle gives a sheaf](ZilberPink/IntegralSheafCocycle.lean). Its sections satisfy the local parallel transport rule. Evaluation detects equality of their germs. Applying this construction to a marked sheaf gives back the original sheaf up to a [natural isomorphism](ZilberPink/IntegralSheafIso.lean) on all opens.

## Filtration and connection

The filtration subspaces live on the actual [complexified stalks](ZilberPink/IntegralSheafComplex.lean) $\mathbb C\otimes_{\mathbb Z}\mathcal L_x$. The flat form has constant rational matrices in the markings. A weight and the first indices of a basis specify the Hodge type. Each fiber must admit a pure polarized splitting inducing the specified steps. There is no holomorphicity condition on that splitting.

In one local chart at each point the two tests apply to [holomorphic germs](ZilberPink/StalkSectionData.lean).

* Every element of $F_x^p$ extends to a section of $F^p$.
* For every such local section, its derivative in any direction belongs to $F_x^{p-1}$ in the flat marking.

Extending an adapted basis gives a common holomorphic frame of all steps near the center. Conversely, the product rule in the inverse frame gives transversality for arbitrary sections. The [equivalence](ZilberPink/FiltrationTransversality.lean) includes the case of repeated Hodge indices. Factoring analytic plots through the chart gives the original [atlas condition](ZilberPink/SheafHodgeVariation.lean).

## Choices and scope

[SheafHodgeInverse](ZilberPink/SheafHodgeInverse.lean) recovers all the original atlas data. [StalkVariationInverse](ZilberPink/StalkVariationInverse.lean) recovers the filtration and the form on the complexified stalks. With the markings fixed, all splitting choices give the same [groups](ZilberPink/StalkSplittingGroups.lean), [levels](ZilberPink/StalkSplittingLevels.lean), [period map and singular locus](ZilberPink/StalkSplittingImage.lean), and [atypical subvarieties](ZilberPink/StalkSplittingLocus.lean) at a fixed domain level.

The construction uses the coordinate model of the base, a fixed Hodge type, and marked trivializations. The connection condition is evaluated in germs. The library does not construct an equivalence of categories with filtered analytic vector bundles on arbitrary ringed spaces. For the comparison of the **output** with the reduced algebraic period image, see [Scope](SCOPE.md#comparison-still-needed).

## Functions on period closures

The [analytic statement](ZilberPink/AnalyticZilberPink.lean) uses a Mathlib sheaf on the input and on each period closure. Lean proves `AnalyticZilberPink ↔ IntegralZilberPink`. Both unrestricted assertions are open in this library.

* The [section ring](ZilberPink/HolomorphicSections.lean) on an open set consists of scalar functions locally represented by the indicated germs. For a period closure, [local embedding coordinates](ZilberPink/PeriodFunctions.lean) identify these with restrictions of ambient holomorphic functions. The construction works for a singular subset.
* The presheaf is a Mathlib sheaf of commutative rings. [Equality in the stalk](ZilberPink/AnalyticGermRing.lean) means equality in some neighborhood. Nonvanishing at the point gives a local inverse. Every stalk is [local and reduced](ZilberPink/AnalyticLocalRing.lean).
* [`HasCoordinates`](ZilberPink/AnalyticOpenChart.lean) asks for a homeomorphism of open sets onto an open neighborhood of zero in $\mathbb C^k$. At **every** point of its source, a scalar function germ is a section germ if and only if it becomes holomorphic in those coordinates. [`periodSpace`](ZilberPink/PeriodImageSheaf.lean) carries the locally ringed space structure. The chart condition is equivalent to the earlier period regularity test, in the same dimension. The [ambient version](ZilberPink/AmbientRegularity.lean) treats the local slice of the generic real domain.
* [`SheafDefect`](ZilberPink/PeriodSheafDefect.lean) tests both dimensions using such coordinates. [`atypicalBySheaf_eq`](ZilberPink/PeriodSheafAtypical.lean) proves equality of the two families of special subvarieties, including those whose entire image consists of singular periods of the base.

These equivalences require no comparison hypothesis. They concern the fixed-level analytic model. A formal comparison with the analytification of the reduced algebraic image closure is still missing. See [the examples](EXAMPLES.md) for an application with a nonempty atypical locus.

## Algebraic and holomorphic regularity

Take any irreducible closed subvariety $Y$ of a projective coordinate model $M$ and any complex point $x\in Y$. In a standard chart $j$ through $x$, let $P$ be the ideal of polynomials vanishing on the chart of $Y$. Put $R=\mathbb C[X_1,\ldots,X_n]/P$ and let $\mathfrak m$ be the kernel of evaluation at the chart coordinates of $x$. The checked local ring is $R_{\mathfrak m}$. The ambient variety may be singular or reducible and the model may be quasi-projective.

- [`localRing_krullDim`](ZilberPink/AlgebraicLocalProjective.lean) identifies its Krull dimension with the height of $Y$ in the poset of irreducible closed subvarieties, the integer used in `sdim`. [Noether normalization and going down](ZilberPink/AlgebraicLocalHeight.lean) give the affine local dimension. Restricting to the chart gives the same global dimension for every chart meeting $Y$.
- [`localGerm_injective`](ZilberPink/AlgebraicLocalGerm.lean) embeds the ring into the germs of scalar functions for the Zariski topology on $Y$ at $x$. [`mem_localGerm_range`](ZilberPink/AlgebraicLocalRatios.lean) identifies its image with the local fractions of polynomials whose denominator is nonzero at $x$. The image is independent of the chart. `localRingEquiv` changes charts preserving each germ.
- [`regularAt_iff_regularLocalRing`](ZilberPink/AlgebraicLocalEquivalence.lean) identifies the holomorphic coordinate test `ComplexGerms.RegularAt` in dimension $k$ with mathlib's `IsRegularLocalRing` and $k=\dim Y$. This also gives the immersed-plot criterion and identifies `coordinateSingular` with failure of local ring regularity. The [affine version](ZilberPink/AlgebraicLocalAffine.lean) works for any prime ideal. [`smooth_iff_regularLocalRing`](ZilberPink/AlgebraicLocalSmooth.lean) identifies the smoothness assumption on an irreducible base with regularity of its local rings at all complex points.

For the forward construction, [local generators](ZilberPink/AlgebraicLocalGenerators.lean) for the maximal ideal give [a locally injective linear projection](ZilberPink/AlgebraicLocalProjection.lean). Full-dimensional immersive plots arbitrarily near the point [give holomorphic inverse coordinates](ZilberPink/AlgebraicLocalRegular.lean). Conversely, [high powers of centered normalization coordinates](ZilberPink/AlgebraicLocalTwistSpan.lean) can be perturbed by specified linear functions while retaining finiteness. This makes the projection [transverse at the point](ZilberPink/AlgebraicLocalTransverse.lean). A function separating that point from the other possible coordinate tuples has a [simple root in its specialized minimal polynomial](ZilberPink/AlgebraicLocalSeparated.lean). A second root would persist and lift nearby, contradicting local injectivity and generic separability. The [centered parameters generate the maximal ideal](ZilberPink/AlgebraicLocalFiber.lean).

For [domain and polarized quotient germs](ZilberPink/AlgebraicLocalQuotient.lean), the same algebraic test applies when an algebraic model of the subset germ and a matching holomorphic identification are supplied. The domain result uses a quotient embedding chart and a biholomorphism on the subset germs. The polarized result uses the relative holomorphic functions in `ModelGerm` and the isometry assumption. Neither requires free stabilizer action. The comparison does not construct a global algebraic model of the period-image closure, equate an upstairs ramified slice with the quotient germ, or treat nonreduced structures. The singularity test in the domain quotient continues to use the reduced analytic closure.
