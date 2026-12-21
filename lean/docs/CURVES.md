# The atypical locus in period dimension one

This guide concerns a smooth irreducible base $X$, a variation $V$ and a fixed rational [domain level](../ZilberPink/IntegralPresentation.lean) $\Gamma$ containing the monodromy group. The base may have any dimension. The finite-union test uses the singularities of the **entire** period-image closure at this level. See [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) for the motivating conjecture, and [the quotient guide](QUOTIENT.md) for the remaining comparison with analytic image germs.

## The reduction

Let $\Phi$ be the period map in this quotient, $T$ the singular locus of its image closure, $a(x)$ the orbit dimension of the point group and $g(x)$ the dimension of that group. Write $a(X)$ and $g(X)$ for their maxima. In period dimension one the [exact point locus](../ZilberPink/ACLCombined.lean) is

$$
\{x:a(x)+2\leq a(X)\}\ \cup\ \{x:g(x)<g(X),\ \Phi(x)\in T\}.
$$

Take any regular map $f:C\to X$ from a smooth irreducible curve inducing a surjection on fundamental groups, as supplied by [the curve construction](MONODROMY.md). [Lean proves the equivalence](../ZilberPink/ADFCriterion.lean) of the following statements.

1. The combined locus for $V$ and $\Gamma$ is a finite union of its qualifying members.
2. The points of $X$ where $a(x)+2\leq a(X)$ have only finitely many distinct periods.
3. On $C$ the variation $f^*V$ has finitely many optima inside $C$ for the defect $a(Z)-\dim Z$.
4. Inside every Zariski-closed subset of $X$, the variation $V$ has finitely many optima.

**Lean does not prove these statements in general.** What it proves unconditionally is that [$T$ is finite](../ZilberPink/ADFFiniteness.lean). This settles the singularity condition in the [two-test criterion](../ZilberPink/ACPCriterion.lean). The [individual fibers](../ZilberPink/ACPFiber.lean) are Zariski closed under the stated rank and level hypotheses. Consequently, the finite-union assertion implies separate finiteness of the numerical locus and properness of both loci.

[The numerical criterion](../ZilberPink/ACPOptima.lean) also proves the equivalence with finite optima on every closed input. Indeed, an optimum strictly inside an irreducible component of its input drops $a$ by at least two. Its special closure contributes to the numerical locus. The optimum is a component of the intersection of this closure with the input.

## Why one curve suffices

* The period rank of the curve image is maximal. [Rank zero is equivalent to finite monodromy](../ZilberPink/ACLCurve.lean), so a surjection on fundamental groups detects positive rank. A full-rank germ in the curve image and [analytic continuation](../ZilberPink/ACLFull.lean) identify the closure of its period image with the whole closure.
* In period dimension at most one, both the closure and its singular locus have [local analytic equations](../ZilberPink/ACLAnalytic.lean). The preimage of $T$ is [proper](../ZilberPink/ACLOmitted.lean). The curve attains all but finitely many periods. At rank one each of its period fibers is finite.
* Equal periods give rationally conjugate groups, hence equal [orbit dimensions](../ZilberPink/ACLFlag.lean) and [group dimensions](../ZilberPink/ACLGroup.lean). For a test constant on fibers, [counting values is equivalent to counting points of the curve](../ZilberPink/ACLFiber.lean).
* [Every proper special subvariety](../ZilberPink/ACLSpecial.lean) has constant period. Every qualifying member is maximal. Over a qualifying value with closed fiber, each member is an irreducible component of the fiber. Conversely a finite union makes each such fiber a finite union of the members it contains. This gives the [two directions of the fiber criterion](../ZilberPink/ACLTest.lean).

## Image closure and fibers on a projected curve

Let a curve come with a finite covering of a punctured affine
line and local holomorphic inverses as specified by
[`CurveProjection`](../ZilberPink/AAGCurveDefs.lean). Map it regularly
into the smooth irreducible base of a variation and take periods
in the chosen rational domain quotient.

* [Local analytic closure](../ZilberPink/ACKClosure.lean) gives finite
  holomorphic equations in flag parameters for the closure of
  these periods. Around any quotient point, every **other**
  sufficiently close point in this closure is attained and is
  regular of dimension one.
* [Finite omissions](../ZilberPink/ACKOmitted.lean) shows that only
  finitely many values are added by taking the closure.
* [Finite fibers](../ZilberPink/ACKFiber.lean) applies to an
  irreducible projected curve. If the period rank on the Zariski
  closure of its image in the base is nonzero, the inverse image
  of any one period class in the curve is finite. More generally,
  the inverse image of any compact analytic subset of the quotient
  is finite or is the entire curve.

The parameter and its reciprocal cover the line using two
closed unit disks. Above each punctured neighborhood the
finite covering splits into finitely many holomorphic branches
after a common power substitution. The [disk
dichotomy](../ZilberPink/ACIEscape.lean) handles each branch, even
at a period value attained only as a limit. Compactness of the
two parameter disks reduces the local image to finitely many
holomorphic arc germs in quotient coordinates. It also gives
a [global finite family of punctured disks](../ZilberPink/ACKGlobal.lean)
whose smaller punctured disks cover the source. Each can add at
most one omitted period. Compact analytic targets give continuation
at each puncture by the identity theorem.

To obtain global finiteness in the noncompact quotient, we also [compare pairs of disks near their punctures](#singular-periods-near-a-puncture).

## Algebraicity of period fibers

For period rank at most one, [every compact analytic subset of the quotient](../ZilberPink/ACPFiber.lean) has Zariski-closed preimage. This includes every singleton. Compactness of the **target subset** supplies a cluster value if a holomorphic punctured disk meets the subset arbitrarily near its center. The [disk extension and identity theorem](../ZilberPink/ACKCompact.lean) then put an entire punctured neighborhood in the preimage.

Here is the [algebraicity criterion](../ZilberPink/ACPClosed.lean). Suppose a subset is classically closed, admits a single holomorphic equation on every plot germ, and passes this punctured-disk test. On any irreducible base where it is proper it has empty classical interior. Project a Zariski open of that base by Noether normalization. A finite intersection of dense open sets gives [an omitted value](../ZilberPink/ACPEmpty.lean). The [product of the sheet equations](../ZilberPink/ACPSheets.lean) defines the projected set on the principal open. On each line through the omitted value, [all sheets lift](../ZilberPink/ACPBranch.lean) after a local power substitution. Punctured-neighborhood avoidance propagates along the line and through the reciprocal coordinate at infinity. Thus [each intersection is finite](../ZilberPink/ACPRays.lean). The polynomial argument below then [rules out Zariski density](../ZilberPink/ACPNondense.lean). Apply this to the closures of the finitely many irreducible pieces of the subset with its induced Zariski topology.

### Finite intersections with lines through one point

[`Coordinates.exists_poly_of_radial_finite`](../ZilberPink/ACOSeparation.lean)
concerns a subset of a principal open of complex affine space. At
each point of the open, membership must be given locally by a
**single** scalar holomorphic equation. If every complex line
through one point of the open outside the set has finite
intersection with it, some nonzero polynomial vanishes on the
whole set. The intersection sizes need no uniform bound. The
conclusion gives containment in a proper algebraic hypersurface.

Invert the radial parameter and clear the denominator defining
the open. The resulting vertical roots grow at most linearly.
Preparation makes each root persist under perturbations. Baire
gives one open piece on which the roots avoid the omitted divisor
uniformly. Near a generic parameter on that piece finitely many
holomorphic graphs cover all roots. The jet dimension estimate
then gives a nonzero polynomial whose product with the divisor
equation has contact of order greater than its degree on every
graph. Its modulus divided by a suitable power of the distance
to the parameter is small both there and at infinity. A positive
maximum farthest from the parameter would persist along the
complex line through those two points by scalar openness on an
analytic germ. This contradicts the choice of maximum. Finally
specialize a nonzero vertical coordinate and return to the
original affine space.

The main intermediate declarations in `Coordinates.Radial` are
`Family.exists_branches`, `exists_contact`,
`Family.vanishes` and `Family.exists_polynomial`.

### Obtaining a single equation for the period test

[`Variation.exists_domain_equation`](../ZilberPink/ACSPreimage.lean)
gives one holomorphic equation on the base near each point
over an analytic subset of the chosen domain quotient. It
assumes a smooth irreducible model, the domain level and
ambient period rank at most one. The proof passes to an
integral presentation to bound the differential rank of
separating quotient coordinates. If the period germ leaves
the subset, a curve with the same local image sees one of
the defining equations vanish only at its center. This
equation suffices on the entire image germ.
`Variation.principal_domain_preimage` gives the resulting
single equation along every holomorphic plot. Compactness
of the target subset is unnecessary for this local step.

## Singular periods near a puncture

On a smooth irreducible base of period rank at most one, `Variation.exists_periodEndCover` uses the curve surjecting on the fundamental group to express the period closure as the closure of a finite union of images of punctured half-disks. These are genuine holomorphic disks in the base. Their period maps take values in the quotient of the generic Hodge domain at the chosen `DomainLevel`. An escaping disk has no cluster value there at the puncture.

`Variation.finite_singular_iff_compatible_ends` characterizes finiteness of the singular set of the entire closure. Near the escaping punctures, every locally varying disk must have regular one-dimensional image germ, and any two locally varying disks taking the same period must have the same image germ there. The second test includes different parameters of a single disk. The first tests the image in quotient coordinates and permits ramification. The proof treats all nonescaping disks and the portions away from punctures by compactness. Off a compact set the germ of the closure is the union of the incoming image germs. Conversely, a varying arc fills a regular curve germ locally.

The individual test has a separate differential proof. `Variation.LogDisk.Lift.lowers` proves Griffiths transversality for the limiting filtration. The varying flag differential, expressed in the logarithmic coordinate and moving frame, extends holomorphically in the disk parameter. If it vanishes identically, the polarized projectors are constant on a high half-plane and a power of the peripheral monodromy fixes a polarized flag. Finiteness of integral flag stabilizers rules this out at an escaping end. `Variation.LogDisk.Lift.eventually_immersed` gives immersion on all logarithmic branches, and `Variation.LogDisk.Lift.period_moving` identifies the actual period classes there.

`Variation.regularImageGerm_of_flags` descends the local inverse of an immersed flag plot to the quotient whenever the flag stabilizer order has a local minimum along the plot. The proof uses local separation on this stratum and preserves stabilizer counts under a simultaneous change of lattice and polarization. `Variation.eventually_regularImageGerm_of_escapes` applies this to a punctured disk. Consequently `Variation.finite_singular_iff_coincident_ends` needs only the coincidence test if the orders are eventually locally minimal along the escaping disks. `Variation.torsionFree_finite_singular_iff_coincident_ends` supplies the latter hypothesis at torsion-free levels. The pair argument below proves the coincidence test and controls the stabilizer orders even at levels with torsion.

## Comparing two logarithmic periods

The comparison in `LogPair.Rigidity` concerns two lifted disks with nonzero nilpotent logarithms. Their parameters approach the punctures independently along an ultrafilter. Suppose varying integral isometries identify the flags on the principal logarithmic branches. [The rigidity theorem](../ZilberPink/ADFRigidity.lean) proves that on this ultrafilter the marking eventually equals one matrix $T$, the nilpotents satisfy $TN_1=cN_2T$ for some positive rational $c$, and the difference $z_2-cz_1$ of the rescaled logarithmic coordinates stays bounded.

`LogPair.eventually_germ_eq` proves the analytic consequence for a fixed marking with that intertwining property. Write $c=a/b$ and substitute $t=u^b$, $s=u^a\exp(2\pi i w)$. The common exponential matrix cancels from the flag test. What remains is a system of holomorphic equations near $(0,w)$ for every finite $w$. By Weierstrass preparation and analytic branching over one scalar parameter, isolated solutions of a plane analytic system cannot accumulate at the center. At any nearby noncentral solution the two original parameters have a locally isolated joint fiber. At least one therefore varies on the solution germ. Its values fill a neighborhood by the scalar open mapping theorem for analytic germs. If both period branches vary, the same applies to the second parameter, giving equality of the two entire period image germs. Compactness makes the argument uniform for bounded $w$. The analytic steps are `ComplexGerms.ZerosAt.nonisolated_plane` and `ComplexGerms.ZerosAt.germ_eq_of_correspondence`.

`LogPair.Rigid.uniform` applies this argument to varying integral markings. For a disk compared with itself at equal parameters, the log-polynomial flag equations of any recurring fixed marking persist on the germ. The resulting `Variation.count_of_pair_rigidity` gives eventual constancy of stabilizer orders along every escaping disk. `Variation.coincidentEnds_of_pair_rigidity` handles distinct parameters, including self-intersections. `Variation.finite_singular_of_pair_rigidity` uses comparison in a single integral presentation to obtain finiteness in the original rational domain quotient at period rank at most one.

### Proof of rigidity

The [two-disk estimates](../ZilberPink/ADEWeights.lean) apply the weight-dependent norm bounds to an integral isometry $T_i$ and to $R_i=T_i^{-1}N_2 T_i$. Work along an ultrafilter. If the first logarithmic height divided by the second tends to zero, $R_i$ has weight at most $-3$ eventually. In the [untwisted frame](../ZilberPink/ADEReturn.lean), it shifts the limiting filtration by at least $-1$ up to an error tending to zero. [Opposition on each Hom weight](../ZilberPink/ADBHom.lean) and reality recover its leading entries from these tests. Discreteness then gives exact vanishing by descent through the weights. This would give $N_2=0$. Interchanging the ends also excludes divergence of the ratio.

For a strictly positive limit, [the markings first stabilize modulo weight $-2$](../ZilberPink/ADGCoarse.lean). Choose a representative $T$ there. [The imaginary part at weight $-2$](../ZilberPink/ADGLeading.lean) then controls the difference $z_2-cz_1$ of the two logarithms, where $c$ is the reciprocal of the limiting height ratio. The argument uses a nonzero graded entry of $N_2T$. Its existence uses the weight bound for the inverse marking.

Suppose $T_i-T$ and $D=TN_1-cN_2T$ have weight at most $k\leq-2$. Modulo weight $k-1$ the untwisted comparison is
$$
\exp(-(z_2-cz_1)N_2)T+(T_i-T)+z_1 D.
$$
The first term has a limit. [Opposition](../ZilberPink/ADGAligned.lean) gives convergence of the entries of the sum of the last two terms in degree $k$. The imaginary parts force the real entries of $D$ in that degree to vanish. The integral markings thus stabilize in that degree, allowing [induction](../ZilberPink/ADGDepth.lean). At the bottom the intertwining is exact. Rationality of both logarithms and of the marking gives [rationality of the multiplier](../ZilberPink/ADFRatios.lean).

## Bounded classes in period rank at most one

For any weight-zero variation and any fixed bound on the polarization, `Variation.eventually_classCount_disk` proves that the number of integral Hodge classes of bounded self-pairing stabilizes on every holomorphic punctured disk. This cardinality is independent of the marking. `Variation.exists_classCount_equation` gives a single holomorphic equation locally on any plot in a subvariety of period rank at most one for the count to reach a specified threshold. The proof uses the derivative rank of the lowering gauge, finite tests on a polarized flag and the image of a holomorphic germ of rank at most one.

On a smooth irreducible base of period rank at most one, `Variation.isClosed_classCount_one` proves Zariski closedness of all such thresholds. `Variation.boundedComponents_one` yields a finite cover by sets of marked classes with Zariski-closed images, each connected by chains of `ClassStep` in the sense of `HasBoundedComponents`. `Variation.period_tensorVariation_le` allows this argument for the weight-zero tensors used in `Variation.closedTensorOrbits_one` and `Variation.closedTransported_one` in arbitrary weight. Combining it with the period closure results gives [`Variation.domainGeometry_one`](../ZilberPink/ADHGeometry.lean) for every group containing monodromy and satisfying `DomainLevel`. The one-equation argument depends on the period rank. Stabilization on individual disks alone does not prove algebraicity of arbitrary higher-codimension Hodge loci.

## Algebraicity of the equal-period relation

Let V be a variation on a smooth irreducible coordinate model. Fix a group containing ambient monodromy and satisfying `V.DomainLevel`. The results use the chosen quotient at this level.

* [EqualPeriodCorrespondence](../ZilberPink/EqualPeriodCorrespondence.lean) and [EqualPeriodDisk](../ZilberPink/EqualPeriodDisk.lean) treat two holomorphic maps from a punctured disk. Frequent equality of their periods at the same parameter near the puncture implies eventual equality. The logarithmic correspondence controls the infinite-monodromy case. `Variation.diskTest_equal_period` applies this to two regular maps into the base in every period rank.
* For period rank at most one, [EqualPeriodPlot](../ZilberPink/EqualPeriodPlot.lean) gives a scalar analytic equation on plots over regular periods. [EqualPeriodRelation](../ZilberPink/EqualPeriodRelation.lean) applies the disk algebraicity criterion there and uses algebraic fibers over finitely many singular periods. `Variation.isClosed_period_relation_one` gives Zariski closedness in the Segre square. `isClosed_equal_period_one` allows arbitrary regular precompositions.
* [EqualPeriodEquations](../ZilberPink/EqualPeriodEquations.lean), [EqualPeriodBounds](../ZilberPink/EqualPeriodBounds.lean) and [EqualPeriodFibers](../ZilberPink/EqualPeriodFibers.lean) bound the degrees of simultaneous homogeneous equations defining fibers of the period map after fixed regular precomposition. For irreducible source they bound the number of components, and the number of points when the fiber is finite. `bound_period_component_sections_one` bounds distinct points of a finite section of one component by bounded-degree equations, away from all other components. The formal statement uses no intersection multiplicities and gives no explicit constants.
* In period dimension one, [EqualPeriodCurve](../ZilberPink/EqualPeriodCurve.lean) relates the base and any auxiliary `SurjectiveCurve` by equal periods. The relation is algebraic with uniformly finite fibers over the base, whose projection covers a nonempty Zariski open. `exists_dominant_period_curve` gives one component dominant over both factors. This correspondence alone does not construct a quotient variety or an algebraic structure on the period domain.

## A generic algebraic model of a period curve

On a smooth irreducible coordinate model with period rank **one**, fix a group containing ambient monodromy and satisfying `Variation.DomainLevel`. [`Variation.exists_period_curve_model`](../ZilberPink/PeriodRationalModel.lean) constructs an irreducible projective curve and a regular map into it from a nonempty Zariski open of the base. On this open two points have equal images exactly when they have equal periods. Only finitely many periods in the original image and finitely many points of the projective curve are missed. An auxiliary curve with surjective map on fundamental groups lands in the open and maps dominantly to the projective curve with finite fibers. These properties are fields of `Variation.PeriodCurveModel`.

The `PeriodRational` modules construct this map in stages.

* `Constructible`, `Projection`, `Fixed`, `Candidates` and `Generic` use Chevalley's theorem and the Nullstellensatz for tests on complex points. A uniquely specified scalar lies in the field generated by the coefficients and the coordinates. Countably many rational expressions cover its graph, and one works on a nonempty Zariski open.
* `Relation`, `Sums`, `Moments`, `Regular` and `CurveCode` encode each period by mixed polynomial moments of its representatives on an auxiliary curve. Its finite fibers have uniformly bounded cardinality. The moments distinguish nonempty fibers. They have constructible graphs and are simultaneously regular on a nonempty open.
* `ImageTest`, `ImageOpen` and `Cofinite` show that the image of an irreducible subvariety under a regular map contains a nonempty relative open of its closure. A second auxiliary curve inside the open of regularity gives the dimension, dominance and finite omissions in `Model`.

The theorem does not identify the quotient as a complex space, produce a canonical quotient curve or extend the regular classification map to every point of the base. It does not assert that the auxiliary curve map is finite as a morphism.

## A curve comparison in period dimension one

Let the base be smooth and irreducible, with an integral polarized
variation of period dimension one. For any smooth auxiliary curve
surjecting on the fundamental group, `Variation.exists_periodCurveFactor`
chooses an irreducible component of the equal-period correspondence
for **actual monodromy**. Over a nonempty Zariski open of the base
its entire preimage in the component is smooth. The first projection
there is regular, surjective, has finite fibers and is a covering
in the complex topology. The second is regular and dominant onto
the curve. `Variation.exists_curve_factor` includes existence of
such a curve. The general projection argument in
`PeriodFactorCollisions` through `PeriodFactorCover` uses common
local coordinates and excludes the image of the graph boundary.

The result compares the two pullbacks of the variation on this
cover. `PeriodFactorJoint`, `PeriodFactorParallel` and
`PeriodFactorPullback` give one reference path whose integral
isometry matches the splittings after transport along **every**
common path. Its stabilizer `identificationLoops` in the fundamental
group of the cover has finite index. `CommonProjectionOpen.index_left`
bounds the index of the first monodromy image by the size of a
covering fiber. `PeriodCurveFactor.index_curve` gives finite index
in the curve monodromy too. `lie_equalities` identifies each
algebraic monodromy Lie algebra with that before pullback.

In `PeriodFactorFlat`, `PeriodCurveFactor.flat_adjoint` gives a
global flat family of integral Hodge isometries for any subsystem
of the generic Lie algebra in the endomorphism variation. This
includes the moving and fixed adjoint systems. A loop fixing the
flag at the maximal reference point acts trivially on that Lie
algebra. For the original variation `flat_of_torsionFree` gives
the same result under torsion-free monodromy. Uniqueness refers to
the prescribed reference isometry. In general the comparison on
the original variation may depend on the path. The proof does
not algebraize the subgroup `identificationLoops`, construct a
variation on the image of the period map, or descend along the
first projection to the original base.

## Finiteness tested on one curve

An independent argument in `PeriodFactorCofinite` and
`PeriodFactorOptima` works with **any** regular map from a smooth
irreducible source for which the pulled-back period is nonconstant.
The map need not be dominant or surjective on fundamental groups.
It misses only finitely many ambient period values. Generic domain
dimension is unchanged and the exceptional points pull back exactly.
`Variation.finiteOptima_iff_nonconstant_one` gives equivalence of
finiteness of source-defect optima for every closed input on the
two bases. On a curve only its whole input is needed.
`Variation.finite_union_iff_nonconstant_curve` identifies this last
test with the chosen atypical-locus conclusion at any domain level.

`PeriodFactorRealization` allows the moving-adjoint realization
and the arithmetic estimates on its auxiliary powers to be sought
for just one such pullback. In the separate case of a local Hodge
representation of the **full** pullback from a system on an
arithmetic curve, `finiteOptima_of_curve_measurements` uses
measurements on that curve and sector comparison when it is
noncompact. It needs no estimates on higher powers.

`PeriodFactorFaithful` produces a smooth curve with nonconstant
period and faithful spreads at every point.
`finiteOptima_iff_faithful_curves_and_higher` reduces arbitrary
period dimension to testing faithful pullbacks of period dimension
at least two and faithful curves of period dimension one.
`PeriodFactorComparison` uses this restriction in
`CurveAndHigherComparisons` and `InducedCurveAndHigherComparisons`.
Either comparison hypothesis together with `HigherPeriodGeometry`
implies `AtypicalLocusConjecture`. Only the sources on which a
realization is required shrink to curves in period dimension one.
Their stable total spaces and the ordinary powers requiring
comparison estimates may have higher dimension. These hypotheses
remain unproved in general.

## One arithmetic base for period dimension at most one

The test curve is the affine line with 0 and 1 deleted, or the projective
line with 0, 1 and infinity deleted. `ThreePointOptima` asks for finitely
many optimal subvarieties of the whole curve for every integral polarized
variation of weight zero on it. The defect uses the dimension of the
source. `threePointOptima_iff_arithmetic_curves` identifies this test with
optimal finiteness for **every** smooth irreducible arithmetic curve,
every weight, and every complex closed input. More generally
`threePointOptima_iff_arithmetic_period_one` gives the same equivalence
on smooth irreducible arithmetic bases of any dimension, for variations
of period dimension at most one. Arithmetic means stability of the
model over the algebraic numbers. There is no arithmetic assumption on
the variation or its periods.

The proof includes the [polynomial case](../ZilberPink/BelyiLine.lean) of [Belyĭ’s construction](https://www.mathnet.ru/eng/sm633). Starting
from any finite set of algebraic inputs, it lowers their degrees by
applying minimal polynomials, including the critical values at each
step. On a set of rational values with at least three elements, it merges
two values using a polynomial proportional to
$(X-a)^m(X-b)^n$, with positive exponents chosen so a prescribed
intermediate rational value is a critical point mapping to 1. The result
is a nonconstant rational polynomial taking all the original inputs and
all its critical points into $\{0,1\}$. Removing the **entire** inverse
image gives a surjective regular map with finite fibers and a classical
covering map. It may delete extra points.

Taking endomorphisms preserves the defect and gives weight zero. Induction
along a finite covering and the local Hodge quotient back to the original
system transfer finiteness. Deleting finitely many points causes no loss
on a curve. A curve carrying the monodromy detects finiteness in period
dimension one. In period dimension zero the orbit dimension is constant.

Equivalently, one tests points where orbit dimension drops by at least
two. One may restrict to systems of period dimension one, generic orbit
dimension at least two, and rank and monodromy dimension at least four.
Another equivalent test uses moving systems with full monodromy Lie
algebra and monodromy dimension equal to rank, with **arbitrary finite
lists of frozen fibers of the same system** added before testing for
drops. The cubic $3z^2-2z^3$ sends the slope-one-half Legendre example
to the test curve. After induction, the fiber over $1/2$ is exceptional
and the system satisfies the rank and dimension restrictions of the point
test.

`rationalWholeTest_iff_threePoint_and_higher` splits the rational affine
test into the three-point test and the original rational test for
variations of period dimension at least two. Neither finiteness test is
proved here. The construction does not give a Belyi map on the original
complete curve or establish arithmetic descent of exceptional points.

### Declarations to check

- `ZilberPink.Belyi.exists_polynomial`
- `ZilberPink.Coordinates.AffineLine.exists_belyi`
- `ZilberPink.Coordinates.AffineLine.exists_belyi_projection`
- `ZilberPink.Coordinates.threePointOptima_iff_arithmetic_curves`
- `ZilberPink.Coordinates.threePointOptima_iff_arithmetic_period_one`
- `ZilberPink.Coordinates.threePointOptima_iff_exceptions`
- `ZilberPink.Coordinates.threePointOptima_iff_samples`
- `ZilberPink.Coordinates.rationalWholeTest_iff_threePoint_and_higher`
- `ZilberPink.Legendre.Dilation.three_point_witness`

## Classifying periods in higher dimensions

[The piecewise regular construction](SHEAVES.md#classifying-periods-without-a-factorization) applies in every period dimension and recovers all image dimensions. It uses finite samples even for infinite fibers. The curve argument above also gives finite omissions and a curve surjecting on fundamental groups.
