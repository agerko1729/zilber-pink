# Integral lattices and analytic period spaces

Related formulations use [closed period embeddings](EMBEDDED.md) or [singletons](POINTS.md). The proposed extension from rational to complex bases by [pointwise matching](../ZilberPink/PointRealizationTest.lean) remains open.

Start with [IntegralZilberPink](../ZilberPink/IntegralZilberPink.lean). The conjecture is a proposition. The proofs establish [equivalent statements and unconditional special cases](NONDENSITY.md). **The unrestricted proposition has no proof here.**

## The local system

A [StalkVariation](../ZilberPink/StalkVariation.lean) uses a Mathlib sheaf of abelian groups on the classical point space of a complex projective model. Its lattice has finite free integral rank $r$. A marking consists of $r$ local sections forming a basis at every stalk of an open set. One such open is chosen at each point.

The [local system equivalence](../ZilberPink/IntegralLocalSystem.lean) checks this description against the following condition. Locally, on **every** smaller open, sections are exactly locally constant functions to $\mathbb Z^r$ under additive identifications commuting with restriction. The proof works for disconnected opens. The [change matrices](../ZilberPink/IntegralSheafOverlap.lean) are locally constant by equality of germs and finiteness of the basis.

Conversely, [a cocycle gives a sheaf](../ZilberPink/IntegralSheafCocycle.lean). Its sections satisfy the local parallel transport rule. Evaluation detects equality of their germs. Applying this construction to a marked sheaf gives back the original sheaf up to a [natural isomorphism](../ZilberPink/IntegralSheafIso.lean) on all opens.

## Filtration and connection

The filtration subspaces live on the actual [complexified stalks](../ZilberPink/IntegralSheafComplex.lean) $\mathbb C\otimes_{\mathbb Z}\mathcal L_x$. The flat form has constant rational matrices in the markings. A weight and the first indices of a basis specify the Hodge type. Each fiber must admit a pure polarized splitting inducing the specified steps. There is no holomorphicity condition on that splitting.

In one local chart at each point the two tests apply to [holomorphic germs](../ZilberPink/StalkSectionData.lean).

* Every element of $F_x^p$ extends to a section of $F^p$.
* For every such local section, its derivative in any direction belongs to $F_x^{p-1}$ in the flat marking.

Extending an adapted basis gives a common holomorphic frame of all steps near the center. Conversely, the product rule in the inverse frame gives transversality for arbitrary sections. The [equivalence](../ZilberPink/FiltrationTransversality.lean) includes the case of repeated Hodge indices. Factoring analytic plots through the chart gives the original [atlas condition](../ZilberPink/SheafHodgeVariation.lean).

## Choices and scope

[SheafHodgeInverse](../ZilberPink/SheafHodgeInverse.lean) recovers all the original atlas data. [StalkVariationInverse](../ZilberPink/StalkVariationInverse.lean) recovers the filtration and the form on the complexified stalks. With the markings fixed, all splitting choices give the same [groups](../ZilberPink/StalkSplittingGroups.lean), [levels](../ZilberPink/StalkSplittingLevels.lean), [period map and singular locus](../ZilberPink/StalkSplittingImage.lean), and [atypical subvarieties](../ZilberPink/StalkSplittingLocus.lean) at a fixed domain level.

### Independence from the lattice presentation

[**`StalkVariation.bku_of_iso`**](../ZilberPink/SheafComparison/Locus.lean) compares two presentations of the same rank and pure weight on one smooth coordinate base. Give an isomorphism of the **integral sheaves** whose complexification preserves every filtration step on each stalk. The comparison allows different polarizations, trivializing opens and orderings of the Hodge indices.

The matrix $e_z$ at the reference point conjugates $\Gamma$ to $e_z\Gamma e_z^{-1}$. Monodromy containment, connected integral level, finite index and neatness transfer. Properness is equivalent at the two levels. **The two sets of atypical subvarieties coincide**, including members qualifying by singularity alone. This assertion compares corresponding levels. It gives no invariance under independent choices of level.

1. [Construct the matrices](../ZilberPink/SheafComparison/Stalks.lean) from the images of basis sections under the sheaf isomorphism.
2. [Intertwine parallel transport](../ZilberPink/SheafComparison/Transport.lean) along each path. Recover the Hodge pieces by intersecting filtration steps with their complex conjugates. Compare period ranks by the kernels of the flag derivatives.
3. [Identify the domain quotients](../ZilberPink/SheafComparison/Identification.lean) by a map of frames $A\mapsto e_z A R$. The constant matrix $R$ accounts for the choice of Hodge indices. The homeomorphism preserves relative holomorphic germs in both directions. Hence it preserves regularity on the **actual** period image of each subvariety and on that of the base.

### Changing the coordinate base

Let $F\colon A\to B$ be a bijection of smooth bases regular in charts in both directions. Use the pullback variation on $A$, the same level and corresponding reference points. [`RegularIso.maximal_atypical_eq`](../ZilberPink/SheafComparison/Base.lean) identifies the two families of maximal members by direct image under $F$. The orbit dimensions and the actual period images agree for corresponding subvarieties. This comparison only requires the level to contain monodromy. Properness is separately equivalent on the two bases.

These results work on the given coordinate models. The connection condition is evaluated in germs. The library does not construct an equivalence of categories with filtered analytic vector bundles on arbitrary ringed spaces. For the comparison of the **output** with the reduced algebraic period image, see [Scope](../SCOPE.md#comparison-still-needed).

## Functions on period closures

The [analytic statement](../ZilberPink/AnalyticZilberPink.lean) uses a Mathlib sheaf on the input and on each period closure. Lean proves `AnalyticZilberPink ↔ IntegralZilberPink`. Both unrestricted assertions are open in this library.

* The [section ring](../ZilberPink/HolomorphicSections.lean) on an open set consists of scalar functions locally represented by the indicated germs. For a period closure, [local embedding coordinates](../ZilberPink/PeriodFunctions.lean) identify these with restrictions of ambient holomorphic functions. The construction works for a singular subset.
* The presheaf is a Mathlib sheaf of commutative rings. [Equality in the stalk](../ZilberPink/AnalyticGermRing.lean) means equality in some neighborhood. Nonvanishing at the point gives a local inverse. Every stalk is [local and reduced](../ZilberPink/AnalyticLocalRing.lean).
* [`HasCoordinates`](../ZilberPink/AnalyticOpenChart.lean) asks for a homeomorphism of open sets onto an open neighborhood of zero in $\mathbb C^k$. At **every** point of its source, a scalar function germ is a section germ if and only if it becomes holomorphic in those coordinates. [`periodSpace`](../ZilberPink/PeriodImageSheaf.lean) carries the locally ringed space structure. The chart condition is equivalent to the earlier period regularity test, in the same dimension. The [ambient version](../ZilberPink/AmbientRegularity.lean) treats the local slice of the generic real domain.
* [`SheafDefect`](../ZilberPink/PeriodSheafDefect.lean) tests both dimensions using such coordinates. [`atypicalBySheaf_eq`](../ZilberPink/PeriodSheafAtypical.lean) proves equality of the two families of special subvarieties, including those whose entire image consists of singular periods of the base.

These equivalences require no comparison hypothesis. They concern the fixed-level analytic model. The [comparison below](#algebraic-period-factorizations) uses a regular factorization with a closed analytic immersion. See [the examples](EXAMPLES.md) for an application with a nonempty atypical locus.

## Algebraic and holomorphic regularity

Take any irreducible closed subvariety $Y$ of a projective coordinate model $M$ and any complex point $x\in Y$. In a standard chart $j$ through $x$, let $P$ be the ideal of polynomials vanishing on the chart of $Y$. Put $R=\mathbb C[X_1,\ldots,X_n]/P$ and let $\mathfrak m$ be the kernel of evaluation at the chart coordinates of $x$. The checked local ring is $R_{\mathfrak m}$. The ambient variety may be singular or reducible and the model may be quasi-projective.

- [`localRing_krullDim`](../ZilberPink/AlgebraicLocalProjective.lean) identifies its Krull dimension with the height of $Y$ in the poset of irreducible closed subvarieties, the integer used in `sdim`. [Noether normalization and going down](../ZilberPink/AlgebraicLocalHeight.lean) give the affine local dimension. Restricting to the chart gives the same global dimension for every chart meeting $Y$.
- [`localGerm_injective`](../ZilberPink/AlgebraicLocalGerm.lean) embeds the ring into the germs of scalar functions for the Zariski topology on $Y$ at $x$. [`mem_localGerm_range`](../ZilberPink/AlgebraicLocalRatios.lean) identifies its image with the local fractions of polynomials whose denominator is nonzero at $x$. The image is independent of the chart. `localRingEquiv` changes charts preserving each germ.
- [`regularAt_iff_regularLocalRing`](../ZilberPink/AlgebraicLocalEquivalence.lean) identifies the holomorphic coordinate test `ComplexGerms.RegularAt` in dimension $k$ with mathlib's `IsRegularLocalRing` and $k=\dim Y$. This also gives the immersed-plot criterion and identifies `coordinateSingular` with failure of local ring regularity. The [affine version](../ZilberPink/AlgebraicLocalAffine.lean) works for any prime ideal. [`smooth_iff_regularLocalRing`](../ZilberPink/AlgebraicLocalSmooth.lean) identifies the smoothness assumption on an irreducible base with regularity of its local rings at all complex points.

For the forward construction, [local generators](../ZilberPink/AlgebraicLocalGenerators.lean) for the maximal ideal give [a locally injective linear projection](../ZilberPink/AlgebraicLocalProjection.lean). Full-dimensional immersive plots arbitrarily near the point [give holomorphic inverse coordinates](../ZilberPink/AlgebraicLocalRegular.lean). Conversely, [high powers of centered normalization coordinates](../ZilberPink/AlgebraicLocalTwistSpan.lean) can be perturbed by specified linear functions while retaining finiteness. This makes the projection [transverse at the point](../ZilberPink/AlgebraicLocalTransverse.lean). A function separating that point from the other possible coordinate tuples has a [simple root in its specialized minimal polynomial](../ZilberPink/AlgebraicLocalSeparated.lean). A second root would persist and lift nearby, contradicting local injectivity and generic separability. The [centered parameters generate the maximal ideal](../ZilberPink/AlgebraicLocalFiber.lean).

For [domain and polarized quotient germs](../ZilberPink/AlgebraicLocalQuotient.lean), the same algebraic test applies when an algebraic model of the subset germ and a matching holomorphic identification are supplied. The domain result uses a quotient embedding chart and a biholomorphism on the subset germs. The polarized result uses the relative holomorphic functions in `ModelGerm` and the isometry assumption. Neither requires free stabilizer action. The comparison does not construct a global algebraic model of the period-image closure, equate an upstairs ramified slice with the quotient germ, or treat nonreduced structures. The singularity test in the domain quotient continues to use the reduced analytic closure.

## Algebraic period factorizations

[Bakker, Brunebarbe and Tsimerman, Theorem 1.1](https://arxiv.org/pdf/1811.12230#page=1), prove that a period map from a reduced separated complex algebraic space of finite type factors through a dominant algebraic map to a reduced quasi-projective variety followed by a closed analytic immersion. The following is a coordinate comparison for such a factorization. **The general existence theorem has not been formalized.**

[Bakker, Brunebarbe and Tsimerman, §6.1](https://arxiv.org/pdf/1811.12230#page=37) take the arithmetic subgroup inside $G(\mathbb Q)$. Here the [definition of level](../ZilberPink/ArithmeticFiniteness.lean) also allows domain-preserving finite extensions outside this group. Testing [universal analytic finiteness inside the group](../ZilberPink/RestrictedLevelZilberPink.lean) suffices for finiteness at all allowed levels. This does not construct algebraic period images at the extended levels.

At a fixed domain level take [a regular map $f:X\to T$ followed by a closed analytic immersion $i$](../ZilberPink/BBTFactor.lean). In local charts of $T$ and the quotient the immersion and its inverse on the image must extend to holomorphic germs in ambient coordinates. Smoothness of $T$ is unnecessary. The hypotheses concern the whole map. Lean proves the comparisons for every irreducible subvariety $Y$ without assuming that any of its images are smooth or that $f$ is proper.

* The classical closure of the periods of $Y$ is the image by $i$ of the complex points of the [Zariski closure](../ZilberPink/ABPDescent.lean) of $f(Y)$.
* On these two closed sets, the [homeomorphism preserves holomorphic scalar germs](../ZilberPink/BBTFunctions.lean). Precomposition induces ring isomorphisms on the sections of every open set, compatible with restriction. [The resulting isomorphism in Mathlib's category of locally ringed spaces](../ZilberPink/BBTSpaces.lean) has underlying map $i$. On the algebraic side [the analytic function sheaf](../ZilberPink/ProjectiveFunctions.lean) uses local extension to projective charts. Its stalks are reduced.
* [The period dimension](../ZilberPink/BBTDimension.lean) is the dimension of the Zariski closure of $f(Y)$. Analytic regularity at a point of the closure agrees with Mathlib's `IsRegularLocalRing` for the **algebraic** coordinate local ring. This compares regularity. It does not identify algebraic and holomorphic functions.
* If $f$ is dominant, the periods attained by $Y$ all lie in the singular part of the image closure precisely when the Zariski closure of $f(Y)$ lies in the singular part of $T$. [The whole atypical family](../ZilberPink/BBTAtypical.lean) is equal for the two tests at the given level.

[AlgebraicZilberPink](../ZilberPink/AlgebraicZilberPink.lean) requires existence of such a dominant factorization at every allowed arithmetic level and finiteness for every supplied dominant factorization. In this way, failure to produce any model cannot make the statement vacuous. Lean proves

$$
\text{AlgebraicZilberPink}
\quad\Longleftrightarrow\quad
\text{AlgebraicPeriodModels}\ \land\ \text{PointDegreeBound}.
$$

Both obligations on the right remain open in Lean. The second [assertion](HEIGHT.md#two-equivalent-open-estimates) is an equivalent form of the analytic conjecture. [A point model](../ZilberPink/BBTPoint.lean) exists at every domain level in period dimension zero. For every supplied dominant model, any one of four conditions on the base suffices for finiteness. They are lattice rank at most three, $p(B)=0$, $a(B)\le 1$, or $p(B)=a(B)$, where $p$ is period dimension and $a$ is generic orbit dimension. The library uses complex coordinate models throughout. It does not construct an analytification functor on arbitrary algebraic spaces.

## Classifying periods without a factorization

The [equal-period relation](../ZilberPink/SubperiodRelation.lean) at a domain level is Zariski closed in the Segre square in every rank. Using this theorem, [Lean constructs a single map](../ZilberPink/PeriodClassPieces.lean) from $X$ to a projective space. Two points have equal coordinates under this map exactly when they have equal periods. The map is regular on the members of a finite cover by smooth locally closed pieces. [One may also choose a regular part](../ZilberPink/PeriodClassModel.lean) inside any prescribed nonempty Zariski open of $X$. Its image contains a nonempty relative open of its irreducible projective closure.

The algebraic construction applies to closed equivalence relations. Use [all nonzero affine representatives](../ZilberPink/TestProjectiveRelation.lean) of the points of a class. In a constructible family on a line, membership is constant off a [uniformly bounded set](../ZilberPink/TestLineDegree.lean) of roots of nonzero polynomial specializations. A [fixed grid](../ZilberPink/TestLineSamples.lean) larger than that bound must meet each cofinite fiber. If the fiber meets the grid, keep its intersection with the grid. Otherwise retain the entire finite fiber. Applying this rule to one coordinate projection at a time gives [bounded finite samples](../ZilberPink/TestSamples.lean) with constructible membership, nonempty on every nonempty fiber. The samples coincide on equal fibers. Distinct classes are disjoint, so their samples differ. [Polynomial moments](../ZilberPink/PeriodRationalRegular.lean) distinguish these finite sets. The resulting map is generically regular on every irreducible subvariety. [Noetherian induction](../ZilberPink/SmoothFinitePieces.lean) gives the finite cover.

[Local sections of regular maps](../ZilberPink/ImagePeriodCoordinates.lean) and [two period-rank inequalities](../ZilberPink/PeriodClassDimension.lean) compare dimensions on the pieces. For every irreducible $Y$, [the greatest dimension](../ZilberPink/PeriodCodeDimension.lean) of an irreducible subvariety in the Zariski closure of its coded image equals $p(Y)$. This includes $Y$ disjoint from the first regular open. [One proper closed subset of the base](../ZilberPink/PeriodCodeAtypical.lean), the preimage of the actual singular periods, then recovers the singularity clause.

The map may jump between pieces. Its image closure can be reducible, and there is no assertion that its singularities are the period singularities. The construction gives no global closed analytic immersion and no field of definition for the map.

### Missed period classes

For any nonempty Zariski open $U$ of the base, let $H$ consist of points whose period has no representative in $U$. [Every irreducible subvariety in the Zariski closure of $H$ has strictly lower period dimension](../ZilberPink/PeriodClassMiss.lean). Finitely many such subvarieties suffice to cover $H$. This can hold even when the deleted subset $X\setminus U$ itself has full period dimension.

A [plot of full rank](../ZilberPink/SaturatedPeriod.lean) realizes every nearby period. Hence on any subvariety of full period rank, the represented classes are dense. The algebraic equal-period correspondence then gives a [nonempty relative open of represented points](../ZilberPink/PeriodClassOpen.lean). The missed points are dense in each component of their closure, excluding full period rank there.

## Levels in the generic group

[Bakker, Brunebarbe and Tsimerman, §6.1](https://arxiv.org/pdf/1811.12230#page=37) use an arithmetic subgroup of the generic group. [GenericPeriodModels](../ZilberPink/GenericLevelImages.lean) adds that membership requirement to the library’s domain, arithmetic and monodromy conditions. It asks for a dominant algebraic period factorization at those levels. Its construction in the general case remains open in Lean. With the models supplied, universal finiteness at just these levels is equivalent to `AnalyticZilberPink`. The converse uses the connected levels on embedded examples, where the identity on the base already supplies a factorization. [ZilberPinkPairs](../ZilberPink/ZilberPinkPairs.lean) separates the existence assertion from the orbit-dimension estimate in both versions.

### Scope of the level comparison

Equivalence across levels here is a statement about **universal finiteness**. The quotient chosen in an individual problem enters its singularity test and can affect which periods are singular. For an explicit computation at the ordered full modular level, see the [shifted Legendre pair](../ZilberPink/BBTSquareShifted.lean). In the singularity clause [every attained period](../ZilberPink/PeriodSheafAtypical.lean) of the special subvariety must be singular in the reduced classical closure at that same level. A singular point somewhere on its image does not suffice.

The analytic statement uses a sheaf of integral lattices and a single pure weight. [The projective smoothness criterion](../ZilberPink/AlgebraicLocalSmooth.lean) compares smoothness with regularity of the local rings. The [classical formulation](CLASSICAL.md) covers unmarked variations with locally free integral sheaves. The [tensor description](HODGE-CLASSES.md) identifies complex points of the Mumford–Tate groups with tensor automorphisms. General scheme analytification, group schemes over arbitrary test rings and construction of a regular algebraic filtered connection on every input are outside these comparisons. Results on simultaneous orbit dimensions for different pure weights alone do not compare the singularities of their period quotients.

[The proper-map equivalence](../THEOREM.md) removes the distinction between attained images and closures on proper maps. The [modular constructions](MODULAR.md) give unconditional instances of existence of algebraic period models.
