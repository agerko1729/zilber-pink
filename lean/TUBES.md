# Integral variations on the total space of a family of punctured lines

[The reduction to two open tests](ZilberPink/TubeExceptionalMatch.lean) is the main consequence for Zilber–Pink. Lean proves

```lean
theorem analyticZilberPink_iff_rationalPoints_of_exceptionalMatch
    (h : ExceptionalArithmeticMatch) :
    AnalyticZilberPink ↔ RationalPointTest
```

Neither test is proved in full. They appear as propositions in the theorem, never as axioms in the library. [POINTS.md](POINTS.md) gives the exact point and orbit conditions. A separate route from period images to the embedded point test uses [existence of algebraic period models](EMBEDDED.md).

## The unconditional family theorem

Take a smooth irreducible parameter space $T$ stable under automorphisms of the complex numbers fixing the algebraic numbers. On a single affine chart remove finitely many disjoint regular section graphs from $T\times\mathbb A^1$. Assume the sections are equivariant, the deleted values are given by designated chart coordinates, and a constant algebraic section avoids the graphs. Call the complement the tube. The [model](ZilberPink/TubeModelOpen.lean) is smooth and stable, its [classical points](ZilberPink/TubeModelTopology.lean) have the expected topology, and the [fiber inclusion](ZilberPink/TubeModelFiber.lean) is regular.

[Theorem `Family.arithmetic_family`](ZilberPink/TubeModelConclusion.lean) gives a single meagre set $E\subset T(\mathbb C)$ with dense complement. On a curve $E$ is countable. For **every** parameter outside $E$ and **every** polarizable integral pure variation on its fiber, an integral weight-zero variation on the tube restricts to a representation containing the moving adjoint monodromy. The base of the new variation is the same tube for every fiber system. Its rank may increase. The input may have fixed factors and arbitrary Hodge indices.

Here “arithmetic” describes the base of the new variation. [`inclusion_off_exceptional`](ZilberPink/TubeModelConclusion.lean) gives an injection on loop representations over $\mathbb C$. It does not require the original lattice to be a direct summand over $\mathbb Z$, and it makes no claim of descent of the differential data to a number field. The resulting arithmetic match for a weight-zero system with full monodromy Lie algebra holds at **every point of that fiber**. Finiteness of all optimal subvarieties on the fiber follows if `RationalPointTest` holds.

## Which complex fibers remain?

[Every configuration has an envelope](ZilberPink/TubeEnvelope.lean) with these properties, with a marked parameter generic over the algebraic numbers and dimension at most the number of punctures. The [exceptional set](ZilberPink/LowFamilyGeneric.lean) comes from images of lower-dimensional analytic maps. Being generic over the algebraic numbers does not show that a point avoids those images.

On the principal affine line, delete the [distinct roots](ZilberPink/TubePrincipalRoots.lean) of its defining equation. If **any** envelope of those roots with **any** algebraic ordinary marking has nonexceptional center, the [regular surjection](ZilberPink/TubePrincipalMatches.lean) transfers the needed match. Thus [`oneArithmeticMatch_iff_exceptional`](ZilberPink/TubeExceptionalMatch.lean) restricts the original test to configurations exceptional on **every** such envelope. This does not assert that there are any such configurations. The size bound concerns each parameter space separately.

Even on $E$, [persistence of the moving marking](ZilberPink/TubeModelPersistent.lean) suffices. This means that in a neighborhood of the marking, the matrices of parallel transport around loops are realized by polarized integral variations with the same form and indices. [Arbitrarily close nonexceptional realizations](ZilberPink/TubeModelApproach.lean) in the marking imply persistence. On a parameter curve it suffices that the marked locus be uncountable in every neighborhood. In fact, [failure of a single match](ZilberPink/TubeModelObstruction.lean) for such a full weight-zero variation forces the marked locus of its moving adjoint into a lower-dimensional set locally, for every finite generating loop set. General persistence remains an open problem in this formalization.

## How the global filtration is constructed

1. [Realizability is closed](ZilberPink/TubeModelPossible.lean) on the covering of matrix markings. Its interior is both open and closed. A persistent marking propagates along every path there. Finiteness of traces at one fiber and the [split fundamental group sequence](PATCHES.md#geometric-finiteness-outside-a-meagre-set) give an integral extension over a subgroup of finite index in the tube group.
2. Read a path by following the base section and then a path in the last fiber. A [loop in the vertical kernel](ZilberPink/TubePathExit.lean) absorbs the difference from the prescribed path. [Transport around a square](ZilberPink/TubePathMark.lean) identifies the vertical operators at the two ends. [Full monodromy Lie algebra](ZilberPink/TransportAdjointFull.lean) persists for every reached weight-zero realization. An intertwiner therefore [identifies Hodge pieces](ZilberPink/TubePathUniqueness.lean). [Changing the last path](ZilberPink/TubePathReading.lean) and [comparing the results](ZilberPink/TubePathIndependence.lean) prove independence of *subspaces*. The chosen basis matrices need not be continuous.
3. [Short path extensions](ZilberPink/TubePathNearby.lean) retain the original fiber path in plane coordinates and add a short terminal segment. The [Hodge projectors are continuous](ZilberPink/TubePathContinuous.lean). Away from the exceptional parameters, [horizontal frames](ZilberPink/TubePathMarked.lean) come from local isomonodromy. [Removability](ZilberPink/TubePathFilled.lean) gives holomorphic horizontal filtrations across the exceptional set. This applies to a marking **already propagated** across the base.
4. Test on [all analytic plots](ZilberPink/TubeModelFlags.lean) of the tube. [Equivariance](ZilberPink/TubePathDeck.lean) and [induction from the subgroup](ZilberPink/TubeInductionInclusion.lean) give the integral variation. Its rank is the moving rank times the index. The comparison uses the identity covering of the fiber.

## Relation to prior work

[Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2), gives equivalences including finite geometric orbit and extension of the polarized variation after finite étale base change, under their hypotheses. [Their Theorem 5.11](https://arxiv.org/pdf/2408.13910v5#page=17) concerns the closed analytic non-abelian Hodge locus, finite over the base, with credit to Simpson and Deligne. The Lean argument above proves a special case of the realization needed in [§7 of the manuscript](../main.tex) by constructing flags and inducing a representation. It does not assume either theorem or prove these equivalences in general. See [PATCHES.md](PATCHES.md) for comparison with Litt and with the arithmetic change of parameter in §6.
