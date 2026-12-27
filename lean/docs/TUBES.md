# Integral variations on the total space of a family of punctured lines

[The reduction to two open tests](../ZilberPink/TubeExceptionalMatch.lean) is the main consequence for Zilber–Pink. Lean proves

```lean
theorem analyticZilberPink_iff_rationalPoints_of_exceptionalMatch
    (h : ExceptionalArithmeticMatch) :
    AnalyticZilberPink ↔ RationalPointTest
```

Neither test is proved in full. They appear as propositions in the theorem, never as axioms in the library. [POINTS.md](POINTS.md) gives the exact point and orbit conditions. A separate route from period images to the embedded point test uses [existence of algebraic period models](EMBEDDED.md).

[Isolation and ordinary traces](ISOLATION.md) gives stronger sufficient conditions for the exceptional test and a centralizer bound that guarantees arithmetic realization without restricting the punctures.

## Geometric transport at a generic parameter

[`ChartFamily.action_closure`](../ZilberPink/FamilyComparison/Comparison.lean) concerns a smooth irreducible coordinate model $T$ stable over $\overline{\mathbb Q}$. In one affine chart, specified coordinates give the punctures and an equivariant polynomial gives the mark. Choose $b\in T$ generic over $\overline{\mathbb Q}$, write $v$ for its chart coordinates, and let $P,x$ be the punctures and mark at $b$. Put $\Pi=\pi_1(\mathbb C\setminus P,x)$.

Two kinds of maps act on $\widehat\Pi$. A loop at $b$ moves the marked line and induces a completed automorphism of its fiber group. An element of $\operatorname{Aut}(\mathbb C/\overline{\mathbb Q}(v))$ acts via finite pointed covers. In the topology of pointwise convergence on maps $\widehat\Pi\to\widehat\Pi$,
$$
\overline{\{\text{maps from loops at }b\}}
=\{\text{maps from field automorphisms fixing }\overline{\mathbb Q}(v)\}.
$$

Thus **each parameter loop** has one field automorphism agreeing on the whole completion. No homomorphism choosing these witnesses is asserted. In the other direction the approximating loop can depend on the finite quotient. There is no requirement that the quotient kernel be stable under either action.

- [Finite covers](../ZilberPink/FamilyComparison/Covers.lean) distinguish the elements after projection to any prescribed finite quotient. Record polynomial equations for the cover and coordinates labeling **all** sheets above the mark. Validity of the data over a varying punctured line is a constructible condition.
- For a prescribed loop use a [primitive element](../ZilberPink/FamilyComparison/PrimitiveElement.lean) after adjoining independent constants. The simple roots over the starting parameter give conjugate data. [Genericity](../ZilberPink/FamilyComparison/GenericLoop.lean) lets the data persist above a Zariski open containing $b$, in which every loop class has a representative. Continue a root along the loop. Lift the square swept out by a fiber loop to compare the two permutations. [Compactness of the relative Galois action](../ZilberPink/FamilyComparison/FieldAction.lean) gives a single field witness for all projections.
- For a prescribed field automorphism, [connect the labeled data to their conjugates](../ZilberPink/FamilyComparison/ConjugatePath.lean) in the invariant constructible locus. The path gives the required agreement after projection. This direction uses stability of $T$ and does not require genericity.

[`finite_iff_coefficient_orbit`](../ZilberPink/FamilyComparison/Comparison.lean) applies the comparison to the whole trace of an integral variation. Its ordinary integer trace has finite geometric orbit exactly when its continuous $2$-adic trace has finite orbit under the indicated field automorphisms. When finite, the two orbits have the same size. If the ordered punctures determine the parameter injectively and the mark is constant and algebraic, [the chart coordinates can be dropped](../ZilberPink/FamilyComparison/Envelopes.lean) in favor of the punctures. Every finite $P$ admits such a family at every algebraic mark outside $P$.

The **arithmetic** group over a number field can also act on $\overline{\mathbb Q}$. The formula above omits this part of the action. See [§6 of the manuscript](../../main.tex), [Riemann existence for finite covers](COVERS.md) and [Litt, Proposition 5.1.10 and Remark 5.1.11](https://arxiv.org/pdf/2409.02234#page=38) for related background and the distinction between geometric and arithmetic finite orbit.

## Arithmetic transport over one number field

Keep the pointed family above. Write $v_t$ for the chart tuple at a parameter $t$. [One number field $E$](../ZilberPink/ArithmeticTransport/Comparison.lean) works for the whole chart. We may require it to contain finitely many prescribed algebraic numbers, for example the coordinates of an algebraic reference point. Put

- $A_t$ equal to the image on the completed fiber group of the field automorphisms fixing $E(v_t)$,
- $G_t$ equal to the closure of the geometric actions at $t$.

Let $\tau$ be the isomorphism of completed fiber groups induced by a path from $y$ to a generic parameter $z$. Lean proves two formulas.

| Hypothesis on $y$ | Image at $z$ |
| --- | --- |
| Generic over $\overline{\mathbb Q}$ | $A_z=\tau A_y\tau^{-1}$ |
| All entries of $v_y$ lie in $E$ | $A_z=G_z(\tau A_y\tau^{-1})$ |

The second row gives a product of subgroups. No unique decomposition or splitting is asserted.

**Which orbits does this compare?** Two traces are *joined* if a path in the family transports one ordinary trace function to the other. At two generic parameters such a transport gives a bijection of the $A_t$-orbits of the full $2$-adic functions, even if the orbits are infinite. At any parameter, [`finite_parameter_iff`](../ZilberPink/ArithmeticTransport/Comparison.lean) transfers **finiteness** between $A_t$ and the full marked action preserving the puncture set and fixing the mark. Their orbit sizes may differ.

For a joined pair of variations with **only $z$ generic**, [`specialize_iff`](../ZilberPink/ArithmeticTransport/Specialization.lean) gives the following criterion.

> The full marked trace orbit at $z$ is finite if and only if the geometric orbit at $z$ and the full marked orbit at $y$ are both finite.

In particular a single arithmetic specialization does not dispense with geometric monodromy of the whole base. A path carrying a trace need not carry a Hodge filtration. The theorem assumes a variation realizing the joined trace on the other fiber.

### How the images are compared

1. [Polynomial equations with labels](../ZilberPink/ArithmeticTransport/Compactness.lean) present finite covers of a fixed sheet number on a converging sequence of punctured lines. After passage to a subsequence the equations and labels converge to valid data. [Bounded interpolation](../ZilberPink/ArithmeticTransport/Separators.lean) prevents sheets from colliding away from the limiting punctures.
2. Reading permutations from labels is [continuous](../ZilberPink/ArithmeticTransport/ParameterSpace.lean). The data are constructible. Two connected actions joined before [conjugation](../ZilberPink/ArithmeticTransport/Conjugation.lean) can be joined after it. The new path need not be the pointwise image of the old path.
3. Given a complex automorphism fixing $E$, one can [choose a new lift](../ZilberPink/ArithmeticTransport/GroundField.lean) fixing any specified generic tuple without changing its action on the algebraic numbers. Lifts at different tuples need only agree on the algebraic numbers. Test their transported actions on [finite quotients](../ZilberPink/ArithmeticTransport/Loops.lean). Their difference lies in $G_z$, and $G_z\subseteq A_z$ by the geometric comparison. At two generic parameters this works in both directions.

[§6 of the manuscript](../../main.tex) uses the standard transport of fiber functors for finite étale covers, compatible with the projection and the section. The coordinate proof here compares **action images on completed fibers**. It does not identify the split étale fundamental group sequences through the finite base changes of §6. See the [test at separated conjugates](PATCHES.md#from-parameters-to-an-orbit) for the additional hypotheses on the Hodge locus and descent.

### What remains for the full trace action

[`allFullOrbits_iff_finite_tests`](../ZilberPink/ArithmeticTransport/Restriction.lean) reduces finiteness in every rank on every complex punctured line to two open tests.

1. On $\mathbb P^1\setminus\{0,1,\infty\}$, at one algebraic mark, prove the [arithmetic return condition](../ZilberPink/ArithmeticTransport/Exceptional.lean) for every integral system of weight zero.
2. For each finite configuration $P$ containing $0,1$ and two algebraically independent punctures, exceptional in every arithmetic envelope, check full finiteness on **one finite list for that configuration**. Its members satisfy the [primitive and residual conditions](#which-betti-inclusions-remain). Their ranks are $6$ or at least $8$, and at most $|P|$.

This cardinality bound works because [nonconstant regular pullback](../ZilberPink/ArithmeticTransport/Restriction.lean) preserves and reflects finite orbit. One can add punctures until their number bounds the monodromy dimension. For a single unchanged configuration, [`finite_full_tests`](../ZilberPink/ArithmeticTransport/Exceptional.lean) instead takes an arbitrary bound on that dimension. The lists are nonconstructive. There is no global finite list or bound for isolated optimal points here.

## Which Betti inclusions remain?

For any finite $P\subset\mathbb C$, any mark $x\notin P$ and any integral polarized pure variation $V$ on the punctured line, [Lean proves the following equivalences](../ZilberPink/FamilyComparison/Betti.lean).

1. The $2$-adic trace function of $V$ has finite orbit under $\operatorname{Aut}(\mathbb C/\overline{\mathbb Q}(P,x))$.
2. [`StableBetti`](../ZilberPink/HorizontalCoverBetti.lean) holds. A regular map to a model stable over the algebraic numbers and a representation there realize the monodromy of $V$ as a subrepresentation upon pullback.
3. In any [faithful spread](REALIZATION.md) of the line, the **original integral lattice** embeds in the restriction of an integral representation of the total group. The embedding has an integral left inverse, which need not be equivariant.

A faithful spread exists at every mark of the line. Changing marks preserves finiteness in (1). The field automorphisms here fix each puncture individually and every algebraic number. The [larger group on the marked line](SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) need only preserve the puncture set and fix the mark.

For a moving adjoint of rank $s$ with geometric trace orbit of size $m$, [the index of a subgroup on which it extends](../ZilberPink/FamilyComparison/Index.lean) is at most $3^{s^2}m$. The character stabilizer contributes $m$. Reduction modulo three controls the second restriction to the geometric algebraic closure. For rank of $V$ at most three or algebraic monodromy dimension at most five, (1)–(3) hold unconditionally and [one index bound](../ZilberPink/FamilyComparison/Envelopes.lean) works for all arithmetic envelopes with punctures $P$ at the center and an algebraic mark. The subgroup itself may vary.

[`primitiveBetti_iff_residual`](../ZilberPink/FamilyComparison/Residual.lean) reduces the **universal** assertion in (3), over all smooth models and supplied faithful spreads, to a single open test. It is also equivalent to Betti inclusion for all systems on one dense open of each model. Test only the following cases of (1).

- Use one mark per puncture set for which **every** arithmetic envelope with a constant algebraic mark has exceptional center. Outside this class the family theorem below applies.
- Test only rationally irreducible full moving systems of weight zero and rank six or at least eight, with [no rational ternary simple ideal](../ZilberPink/PermutedSpinTest.lean). Rank six also requires a real quadratic multiplier whose sign can change along loops.

[Ordinary trace conditions](SPECTRA.md) suffice for (1) by persistence of the moving system. Decomposing this system and inducting on monodromy dimension give the restricted test. Reduction of a general base to a line can increase the rank by the degree of a finite cover. The [ternary ideal argument](REALIZATION.md#realization-on-a-closed-fiber) gives finite geometric character orbit on every supplied faithful spread if the original rank is at most three or the monodromy Lie dimension is at most five. It gives no uniform bound for the stabilizer index across spreads.

A representation obtained by (3) carries no specified horizontal Hodge filtration. The [separated-parameter criterion](PATCHES.md#from-parameters-to-an-orbit) still requires transported variations with finite restricted orbit. Neither the universal Betti test nor the two [isolated-point estimates](MOVING-POINTS.md) are established here.

## The unconditional family theorem

Take a smooth irreducible parameter space $T$ stable under automorphisms of the complex numbers fixing the algebraic numbers. On a single affine chart remove finitely many disjoint regular section graphs from $T\times\mathbb A^1$. Assume the sections are equivariant, the deleted values are given by designated chart coordinates, and a constant algebraic section avoids the graphs. Call the complement the tube. The [model](../ZilberPink/TubeModelOpen.lean) is smooth and stable, its [classical points](../ZilberPink/TubeModelTopology.lean) have the expected topology, and the [fiber inclusion](../ZilberPink/TubeModelFiber.lean) is regular.

[Theorem `Family.arithmetic_family`](../ZilberPink/TubeModelConclusion.lean) gives a single meagre set $E\subset T(\mathbb C)$ with dense complement. On a curve $E$ is countable. For **every** parameter outside $E$ and **every** polarizable integral pure variation on its fiber, an integral weight-zero variation on the tube restricts to a representation containing the moving adjoint monodromy. The base of the new variation is the same tube for every fiber system. Its rank may increase. The input may have fixed factors and arbitrary Hodge indices.

Here “arithmetic” describes the base of the new variation. [`inclusion_off_exceptional`](../ZilberPink/TubeModelConclusion.lean) gives an injection on loop representations over $\mathbb C$. It does not require the original lattice to be a direct summand over $\mathbb Z$, and it makes no claim of descent of the differential data to a number field. The resulting arithmetic match for a weight-zero system with full monodromy Lie algebra holds at **every point of that fiber**. Finiteness of all optimal subvarieties on the fiber follows if `RationalPointTest` holds.

## Which complex fibers remain?

[Every configuration has an envelope](../ZilberPink/TubeEnvelope.lean) with these properties, with a marked parameter generic over the algebraic numbers and dimension at most the number of punctures. The [exceptional set](../ZilberPink/LowFamilyGeneric.lean) comes from images of lower-dimensional analytic maps. Being generic over the algebraic numbers does not show that a point avoids those images.

On the principal affine line, delete the [distinct roots](../ZilberPink/TubePrincipalRoots.lean) of its defining equation. If **any** envelope of those roots with **any** algebraic ordinary marking has nonexceptional center, the [regular surjection](../ZilberPink/TubePrincipalMatches.lean) transfers the needed match. Thus [`oneArithmeticMatch_iff_exceptional`](../ZilberPink/TubeExceptionalMatch.lean) restricts the original test to configurations exceptional on **every** such envelope. This does not assert that there are any such configurations. The size bound concerns each parameter space separately.

Even on $E$, [persistence of the moving marking](../ZilberPink/TubeModelPersistent.lean) suffices. This means that in a neighborhood of the marking, the matrices of parallel transport around loops are realized by polarized integral variations with the same form and indices. [Arbitrarily close nonexceptional realizations](../ZilberPink/TubeModelApproach.lean) in the marking imply persistence. On a parameter curve it suffices that the marked locus be uncountable in every neighborhood. In fact, [failure of a single match](../ZilberPink/TubeModelObstruction.lean) for such a full weight-zero variation forces the marked locus of its moving adjoint into a lower-dimensional set locally, for every finite generating loop set. General persistence remains an open problem in this formalization.

## How the global filtration is constructed

1. [Realizability is closed](../ZilberPink/TubeModelPossible.lean) on the covering of matrix markings. Its interior is both open and closed. A persistent marking propagates along every path there. Finiteness of traces at one fiber and the [split fundamental group sequence](PATCHES.md#geometric-finiteness-outside-a-meagre-set) give an integral extension over a subgroup of finite index in the tube group.
2. Read a path by following the base section and then a path in the last fiber. A [loop in the vertical kernel](../ZilberPink/TubePathExit.lean) absorbs the difference from the prescribed path. [Transport around a square](../ZilberPink/TubePathMark.lean) identifies the vertical operators at the two ends. [Full monodromy Lie algebra](../ZilberPink/TransportAdjointFull.lean) persists for every reached weight-zero realization. An intertwiner therefore [identifies Hodge pieces](../ZilberPink/TubePathUniqueness.lean). [Changing the last path](../ZilberPink/TubePathReading.lean) and [comparing the results](../ZilberPink/TubePathIndependence.lean) prove independence of *subspaces*. The chosen basis matrices need not be continuous.
3. [Short path extensions](../ZilberPink/TubePathNearby.lean) retain the original fiber path in plane coordinates and add a short terminal segment. The [Hodge projectors are continuous](../ZilberPink/TubePathContinuous.lean). Away from the exceptional parameters, [horizontal frames](../ZilberPink/TubePathMarked.lean) come from local isomonodromy. [Removability](../ZilberPink/TubePathFilled.lean) gives holomorphic horizontal filtrations across the exceptional set. This applies to a marking **already propagated** across the base.
4. Test on [all analytic plots](../ZilberPink/TubeModelFlags.lean) of the tube. [Equivariance](../ZilberPink/TubePathDeck.lean) and [induction from the subgroup](../ZilberPink/TubeInductionInclusion.lean) give the integral variation. Its rank is the moving rank times the index. The comparison uses the identity covering of the fiber.

## Relation to prior work

[Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2), gives equivalences including finite geometric orbit and extension of the polarized variation after finite étale base change, under their hypotheses. [Their Theorem 5.11](https://arxiv.org/pdf/2408.13910v5#page=17) concerns the closed analytic non-abelian Hodge locus, finite over the base, with credit to Simpson and Deligne. The Lean argument above proves a special case of the realization needed in [§7 of the manuscript](../../main.tex) by constructing flags and inducing a representation. It does not assume either theorem or prove these equivalences in general. See [PATCHES.md](PATCHES.md) for comparison with Litt and with the arithmetic change of parameter in §6.

## Transcendence degree and uniformity

In the following results the exceptional set is independent of the variation, its rank, and the number of finite punctures. Write $K(a)$ for the subfield of complex numbers algebraic over the field generated by the entries of a finite tuple $a$ over the rationals. [Lean identifies](../ZilberPink/StrataTubeAdjoin.lean) this set with the matroid closure used in the definitions.

* For any finite puncture set $P$ of transcendence degree at most $k$, if it is exceptional on every envelope, **every** $l$-tuple from $P$ lies in a [fixed union](../ZilberPink/StrataTubeImages.lean) of countably many analytic images of dimension less than $k$. For $l=k$ this union is meagre. [There are no such configurations](../ZilberPink/StrataTubeObstruction.lean) at $k=0$, and only countably many possible configurations at $k=1$.
* If the $k$-tuple $a$ lies outside this union for $l=k$, [every finite subset of $K(a)$](../ZilberPink/StrataTubeField.lean) gives a punctured line on which the moving system of each variation has an arithmetic loop realization. The proof [adjoins all entries of $a$ to the deleted points](../ZilberPink/StrataTubeRestrict.lean), then deletes those auxiliary section graphs from the list on the same envelope. Exceptionality for the original configuration would imply exceptionality for the enlarged one. The bound on the parameter dimension uses [a locally isolated coordinate fiber](../ZilberPink/StrataTubeCut.lean) and [independence of the chart parameters](../ZilberPink/StrataTubeIndependent.lean).

[CrossTubeAffine](../ZilberPink/CrossTubeAffine.lean) shows that the property
of having an arithmetic full match at every point for every full
weight-zero variation descends under surjective regular maps. In
particular, it is invariant under complex affine changes of coordinate
on a punctured plane. [CrossTubeNormalize](../ZilberPink/CrossTubeNormalize.lean)
proves the property unconditionally for at most two finite punctures.
[CrossTubeRatio](../ZilberPink/CrossTubeRatio.lean) gives a single countable
set of transcendental exceptions for three finite punctures. For distinct
`u,v`, the test on the third puncture `t` is that `(t-u)/(v-u)` avoids
the set. Further punctures with algebraic normalized coordinate are
allowed. The result does not specify the elements of the exception set
or assert that any exceptions occur. The match is pointwise and the
arithmetic base and variation may vary with the point.

## Changing the coefficient embedding

The [theorem on conjugation](../ZilberPink/StrataTubeEquations.lean) is an alternative to the two tests at the top of this page.

```lean
theorem analyticZilberPink_iff_rational_invariance :
    AnalyticZilberPink ↔ RationalPointTest ∧ ConjugationInvariance
```

For a nonzero affine equation $p$, write $B=\{p\ne 0\}$. The assertion `UniversalBound p` requires that for **each** integral variation on $B$ there is a nonempty Zariski open $U$ such that
$$a(B)-a(Y)\le \dim B-\dim Y$$
for every irreducible closed $Y$ meeting $U$. Here $a$ denotes the generic Hodge orbit dimension. The open can depend on the variation. `ConjugationInvariance` asks that the truth of this assertion be unchanged under every field automorphism of the complex numbers fixing the algebraic numbers, applied only to the coefficients of $p$. **Neither conjunct is proved.** In particular the theorem gives no action of discontinuous field automorphisms on Hodge variations.

The main steps are as follows.

1. For each $k$, [enlarge the exceptional set](../ZilberPink/StrataTubeResidual.lean) of $k$-tuples by the parameters $a$ where, for some $d$, the exceptional $(k+d)$-tuples $(a,x)$ have a nonmeagre section in $x$. The [category form of the Kuratowski–Ulam theorem](../ZilberPink/BaireSliceMeagre.lean) keeps the enlarged set meagre.
2. Fix $a$ outside this set and a nonzero equation with coefficients in $K(a)$ in any positive dimension $d$. For every $x\in B$ outside the exceptional section choose a [quadratic curve](../ZilberPink/StrataTubeQuadratic.lean) through $x$ surjective on fundamental groups. Its punctures lie in $K(a,x)$. A full weight-zero variation therefore admits [pointwise arithmetic matches](../ZilberPink/StrataTubePoint.lean) off a meagre set. [One fixed full variation on one arithmetic base](../ZilberPink/StrataTubeConclusion.lean) supplies matches on a nonempty Zariski open. These conclusions are unconditional.
3. **Assume the rational point test.** Finiteness on the target yields the orbit estimate for each full weight-zero variation. The equations defining all ordinary powers of $B$ still have coefficients in $K(a)$. Apply the estimate to the moving adjoint on a sufficiently large power to [include arbitrary fixed factors](../ZilberPink/StrataTubeGeneric.lean). This proves `UniversalBound p`, which alone gives no bound for subvarieties confined to $B\setminus U$.
4. The orbit of a transcendence basis of the coefficient field under the indicated automorphisms has [meagre complement](../ZilberPink/StrataTubeConjugate.lean). Consequently **some** conjugate of every equation satisfies the universal bound under the rational point test. Conjugation invariance would transfer this to the original equation. Conversely the analytic conjecture implies the universal estimate for every equation and the rational point test.

The exceptional coefficient set in this argument is [covered by countably many holomorphic images of lower dimension](../ZilberPink/AnalyticFiberField.lean). It is empty for $k=0$ and countable for $k=1$. Its complement is path connected. To get this strengthening, project each lower-dimensional parametrization to the first coordinates. The [critical values](../ZilberPink/AnalyticFiberCritical.lean) have lower dimension. Over other parameters the [remaining images](../ZilberPink/AnalyticFiberSmall.lean) have meagre sections by the analytic rank theorem.
