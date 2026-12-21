# Quantitatively separated parameters

Lean proves that every open coordinate polydisk contains a separated point. On a parametrized leaf with a regular tangent frame and a regular image map, it finds parameters with separated images arbitrarily close to an algebraic starting point. This gives the separation assertion of [§6.3 of the manuscript](../../main.tex) in fixed affine coordinates. The namespace is `ZilberPink.Separation`.

## Which polynomials are tested?

Fix affine coordinates and a set $S\subseteq\mathbb C^d$. At each natural number $M$, [`affineTests d M`](../ZilberPink/QPHeight.lean) includes every polynomial obtained from a polynomial $q$ over a number field $K$ by an embedding into $\mathbb C$ such that

$$
\deg q\le M,\qquad [K:\mathbb Q]\le M,\qquad
\frac{\operatorname{logHeight}_K(1,(q_\alpha)_{\alpha\in\operatorname{supp}q})}{[K:\mathbb Q]}\le M.
$$

Here $q_\alpha$ are the nonzero coefficients and $\deg$ is total degree. The logarithm is natural. Including $1$ bounds the scale of the coefficients. Each test has one common coefficient field, which may vary between tests.

[`SeparatedOn S y`](../ZilberPink/QPHeight.lean) requires $y\in S$ and integers $c,M_0\ge0$ such that for **every** $M\ge M_0$ and **every** test $p$ at that scale,

$$
(\exists x\in S,\ p(x)\ne0)\quad\Longrightarrow\quad |p(y)|\ge\exp(-M^c).
$$

The definition implements the test in [§6](../../main.tex) with Mathlib’s number field height. Rounding the exponent up to a natural number weakens the lower bound for $M\ge1$. The proof uses a larger list, [`ZilberPink.Precision.tests`](../ZilberPink/HeightTests.lean), with individual base-two heights at scale $2M$. `affineTests_subset` proves the inclusion needed for counting. The results use fixed coordinates throughout. They do not establish invariance under a change of affine embedding. [`SeparatedOn.eq_zero_iff`](../ZilberPink/QPGeneric.lean) proves that every polynomial over the algebraic numbers vanishing at $y$ vanishes on $S$.

## Open polydisks

[`exists_separated`](../ZilberPink/QPTests.lean) gives a point $y$ arbitrarily close to any prescribed tuple. [`Separated.joint_logHeight`](../ZilberPink/QPHeight.lean) gives the exponent $22+10d$ for all nonzero tests. `Separated.integer_bound` gives a constant $C$ depending on $y$ such that, for all natural numbers $D,H$ and every nonzero integer polynomial of degree at most $D$ with coefficients of magnitude at most $2^H$,

$$
|p(y)|\ge \exp\bigl(-(C+D+H)^{21+10d}\bigr).
$$

[The induction](../ZilberPink/QPSeparated.lean) chooses coordinates one at a time, controlling the leading coefficient and avoiding small disks around roots. The polydisk argument alone gives no control over restrictions to a lower-dimensional analytic leaf.

## Regular images of leaves

Fix maps $g\colon\mathbb C^d\to\mathbb C^n$ and $F\colon\mathbb C^d\to\mathbb C^m$. Only their germs at zero matter. Here $g$ parametrizes the **source leaf** and $F$ is the composite with the manuscript's map to the parameter space. [§6.3](../../main.tex) uses the letter $g$ for the latter map.

[`Curve.TangentFrame.exists_separatedOn_closure`](../ZilberPink/QCLeaf.lean) has the following hypotheses.

* $g$ is holomorphic at $0$, and each coordinate of $g(0)$ is algebraic over $\mathbb Q$.
* $Dg(0)$ is injective. There is an $n\times d$ matrix $V(t)$ whose columns span a space containing the range of $Dg(t)$ for every $t$ sufficiently near $0$.
* Each entry of $V(t)$ and each coordinate of $F(t)$ is [a ratio of two polynomials in $g(t)$](../ZilberPink/RegularRelations.lean) with algebraic coefficients and denominator nonzero near $0$.

Let $S$ be the common zero set in $\mathbb C^m$ of every polynomial over $\overline{\mathbb Q}$ vanishing on $F$ near $0$. **For every neighborhood $U$ of $0$, some $t\in U$ satisfies `SeparatedOn S (F t)`.** For a prescribed $S$, `TangentFrame.exists_separatedOn` requires $F(t)\in S$ near $0$ and that every such relation vanish on $S$. The theorem allows a critical point of the image map and a zero-dimensional image.

[Independent rows of $V$](../ZilberPink/QCReparam.lean) give local coordinates on the source leaf. In those coordinates the derivatives of $g$ and of the [adjoined graph of $F$](../ZilberPink/QCRegularImage.lean) are regular in the augmented tuple. For small rational $r>0$ the proof uses the arc

$$
z_i(t)=r\bigl(\exp(-t^{d+1}-t^{i+1})-1\bigr),\qquad 0\le i<d.
$$

[The arc and its limit](../ZilberPink/QCCurve.lean) fit in any prescribed neighborhood of $0$ along the positive real ray and a sector around it. The common exponent $t^{d+1}$ separates Taylor degrees. Within each degree the other exponents [distinguish monomials](../ZilberPink/QCRates.lean). An analytic relation on the arc therefore [vanishes on the chart](../ZilberPink/QCDense.lean). Adjoining time and the exponential coordinates gives a [rational differential equation](../ZilberPink/QCExtended.lean). This implements the idea of §6.3 with a different arc and avoids a separate lift of the image arc.

## Multiplicity and separation along a trajectory

Let $\gamma$ be a holomorphic curve germ $(\mathbb C,0)\to\mathbb C^n$ [solving a polynomial differential equation](../ZilberPink/QTTrajectory.lean). [`Follows.multiplicityBound`](../ZilberPink/QJTrajectory.lean) gives constants $C,a$ such that for **all** complex polynomials $P$ with $P\circ\gamma$ nonzero as a germ,

$$
\operatorname{ord}_0(P\circ\gamma)\le C(1+\deg P)^a.
$$

[The radical bound](../ZilberPink/QKRadical.lean) puts $q^{(D+2)^{4^n}}$ in any ideal generated in degrees at most $D$ whenever $q$ belongs to its radical. Applying it to ideals of successive derivatives forces [strict increases of prime height](../ZilberPink/QJDrop.lean) until a nonzero derivative occurs, with [polynomial growth in the degree](../ZilberPink/QJCost.lean). This proves the estimate needed here. The sharper bound cited in §6.3 from Gabrielov, Theorem 2(i), is outside this result. For affine-linear fields, [`Follows.order_affine_lt`](../ZilberPink/QTAffineField.lean) gives the strict upper bound $(1+\deg P)^n$.

For separation, assume the starting point and the field coefficients are algebraic. Let $u$ be a coordinate projection of $\gamma$.

1. [`Follows.taylor_lower`](../ZilberPink/QTCoefficient.lean) gives, for each natural $b$, some $c\ge b$ such that for all sufficiently large $M$, every test $p$ and every $v\le M^b$, each nonzero coefficient $(p\circ u)^{(v)}(0)/v!$ has magnitude at least $2^{-M^c}$. This uses the differentiation argument of §6.3, with [common denominators and bounds on conjugates](../ZilberPink/QTIterate.lean).
2. Suppose $u$ lies locally in $S$ and every algebraic polynomial relation on its germ vanishes on $S$. [`Follows.testJetBound`](../ZilberPink/QTOrder.lean) and the multiplicity bound control the first nonzero Taylor coefficient. [`exists_on_arc`](../ZilberPink/QPArc.lean) finds a single parameter for all sufficiently large scales by Cauchy's inequality, [divided differences](../ZilberPink/QPDivided.lean) and [Borel–Cantelli](../ZilberPink/QPDisks.lean).
3. If $u$ also lies locally in $T$, [`Follows.closure_separatedOn_of_dense`](../ZilberPink/QJTrajectory.lean) puts $u(0)$ in the ordinary closure of points in $T$ separated on $S$. `FollowsRational.closure_separatedOn_of_dense` allows a common denominator nonzero at the initial point.

## Scope

The leaf theorem supplies the dense trajectory, its multiplicity bound and the separated parameter. Applying it to the Hodge locus in [§§6.2–6.3](../../main.tex) still requires the leaf chart, the regular tangent and image data, the algebraic starting presentation and the identification of the image germ's algebraic closure with the desired parameter space. The [propagation argument](#propagation-at-a-generic-complex-parameter) handles the algebraic closure step. Constructing the presentations and transporting the arithmetic fundamental group action remain open.

## The auxiliary curves in §7.1

[§7.1 of the manuscript](../../main.tex) applies the character argument of §3 to the parameter problem of §6. It uses the fine and coarse sheets in [OpenAI, *Monodromy and algebraic relations among periods*, §4.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1668-L1778). The results below start with plane equations and a marked root tuple. The prior construction of those data with the required congruence is still open in Lean.

### Specialization and deletions

[Slice.value](../ZilberPink/ParameterSlice.lean) identifies a polynomial in the root, the parameter and $d$ more coordinates with a plane equation after fixing the last $d$ coordinates. [Slice.small](../ZilberPink/ParameterSliceCost.lean) uses the arithmetic test of [the affine guide](AFFINE.md) and bounds on the fixed coordinates. It gives polynomial bounds for the bidegree, the field degree, the logarithm of a common denominator and the logarithms of conjugate sizes. The exponent can depend on $d$. These bounds suffice for the later subpower limit. They do not assert the sharper asymptotics in the manuscript.

Call the common bound $k$. [Clearing a tuple](../ZilberPink/ParameterTuple.lean) gives bounds on projective field height. The [discriminant estimate](../ZilberPink/ParameterDiscriminant.lean) uses the determinant of the modified Sylvester matrix. Expansion by rows gives polynomial bit bounds. There are at most $k+2k^2$ distinct [deletions](../ZilberPink/ParameterBranch.lean) from the leading coefficient and the discriminant of one equation. For a covering we require positive degree and nonzero discriminant **after** specialization. The empty root multiset of the zero polynomial would not justify removing only finitely many values. A [Bézout identity](../ZilberPink/ParameterSeparable.lean) proves constant degree and separability off the deletions.

### The component through the center

[System](../ZilberPink/ParameterRootSpace.lean) takes $n$ equations and a finite set of deleted values containing all the required deletions. Over the remaining plane, the usual topology on the [space of tuples](../ZilberPink/ParameterSystemCover.lean) gives a covering. The size of the full fiber is exactly the product of the degrees. The path component through a prescribed tuple covers the whole remaining plane with degree at most $k^n$.

Simple roots give holomorphic local coordinates. [Analytic continuation](../ZilberPink/ParameterRootIdentity.lean) propagates polynomial equations from a neighborhood of the marked tuple throughout the component. Its vanishing ideal is prime. [Classical connectedness of the principal open](../ZilberPink/ParameterRootAlgebraic.lean) in the zero locus gives the reverse inclusion, so this principal open consists of exactly the chosen component. [System.curveModel](../ZilberPink/ParameterCurveModel.lean) constructs a smooth irreducible model of dimension one. Its classical points are homeomorphic to the component, with the specified parameter and root coordinates. No degree or height bound for equations isolating this component is used.

Choose indices for the sites and inverse pairwise differences. [Labels](../ZilberPink/ParameterGapSystem.lean) asks for each inverse relation as a **germ** at the center. Equality at the center alone would not suffice. The relations continue and give distinct holomorphically varying sites with the required equation bounds everywhere on the component.

### Invariance on the curve and finite orbit on its image

[SmallTest](../ZilberPink/CharacterRootPrecision.lean) lists the bounds on the equations, additional deleted values, marked parameter and initial energy. It also requires a positive character with integral realization. For fixed rank and fixed numbers of equations and sites, [the precision bound](../ZilberPink/ParameterSmallBudget.lean) works eventually whenever the integer bound $k$ is subpower in $m$. This means that $k^a\le m$ eventually for each fixed natural number $a$ as $m\to\infty$.

The two energy bounds, positivity and trace realization follow [uniformly near one positive integral character](../ZilberPink/CharacterEnergyNear.lean). Being near here means transport by a small smooth change of pointed plane with smooth inverse. This condition holds on a neighborhood in the character cover. The proof compares the two infima within a factor of two.

[The lifting and image theorems](../ZilberPink/CharacterSmallImage.lean) give integral invariance from invariance modulo $2^m$ under the stated bounds. They use [the reciprocal-energy inequality](ENERGY.md#the-reciprocal-sign-for-the-whole-energy-infimum). The image theorem uses a regular map from the curve into a smooth model. The pointed planes on the curve must agree with the pullback of the family on the target. The orders of the sites may differ.

The configuration in that construction uses an auxiliary base point. For a prescribed moving section, [a second lifting theorem](../ZilberPink/CharacterPrescribedMark.lean) controls the section as an extra site, including its inverse differences from the punctures. The controlled coordinates may include more points. [Local separation](../ZilberPink/CharacterIncludedSites.lean) identifies each continuous puncture label with a single holomorphic branch. The height bound then gives [stabilizer equality](../ZilberPink/CharacterMarkedSubset.lean) directly for the given mark.

[Continuation into a closed affine chart](../ZilberPink/RootChartContinuation.lean) constructs a regular map on the component if polynomial coordinate formulas land in that chart on the marked germ. The proof uses all the chart equations. This step leaves open the arithmetic construction of a germ with the required bounds and congruence.

On a [smooth open of the image closure](../ZilberPink/ParameterImageCore.lean) the source can be restricted to give a surjective regular map. [Dominance gives finite index](../ZilberPink/MultisectionIndex.lean) on fundamental groups. The initial character can be transported by arbitrarily little on the source to give a finite orbit on this open. The bound is the index, which need not be uniform. [For a nonconstant map](../ZilberPink/ParameterImageCurve.lean) the image closure has dimension one. This result does not give finite orbit on the entire parameter base.

## Propagation at a generic complex parameter

[PropagationData](../ZilberPink/AdherenceDatum.lean) is a local test in an affine chart of the actual parameter base. A label in the character cover specifies both a parameter and a marking. If the parameter is generic over the algebraic numbers and the following data exist, the stabilizer of its integral character has finite index.

1. An analytic parameter locus through the given point.
2. A [countable cover](../ZilberPink/AdherencePropagation.lean) with an arithmetic presentation of the leaf at regular algebraic points where a single piece contains the whole locus germ.
3. [Approaching maps and twist tests](../ZilberPink/AdherenceIsolation.lean) at each nearby locus point with a nonalgebraic coordinate.
4. Finite orbit **on the whole base** for nearby marked characters at separated parameters of the locus.

[Section 6 of the manuscript](../../main.tex) proposes Hodge-theoretic constructions for these data. **Lean has not constructed them in general.** In particular, the finite orbit on an open of a curve image proved conditionally above need not be a finite orbit on the whole base.

### The same witness for every twist

Keep fixed the coordinates of the test point that are already algebraic. On a closed set fixing them, assume the joint value of a family of continuous functions detects membership in the locus locally. The point is approached by maps from connected smooth models. In the marking neighborhood their values lie in the closed set, and each function is locally constant along each source there. The values can differ from one source to the next.

[Local path connectedness](../ZilberPink/AdherenceTwists.lean) gives joint local constancy even for uncountably many tests. A [nonconstant regular map in an affine chart](../ZilberPink/AdherenceCoordinates.lean) has a coordinate whose image omits only finitely many values, so it leaves every compact ball. The [image of the compact boundary](../ZilberPink/AdherenceExit.lean) in the Hausdorff product of test values is closed. It contains the values of the approaching points and therefore the value at the reference point. One other point has all the required values simultaneously. This rules out isolation on every coordinate slice defined by algebraic constants.

### Preserving genericity

The [regular patch theorem](../ZilberPink/AdherenceRegular.lean) holds at **every** point of a local analytic zero set. In any neighborhood there is a regular chart for the full germ at a nearby point. Any analytic subset of the neighborhood that contains this chart germ contains the original point. The proof uses a finite Weierstrass projection, induction on the ambient dimension and holomorphic branches over a generic parameter. A [single fixed window](../ZilberPink/AdherenceTests.lean) works for every test subset. The patch can be [recentered](../ZilberPink/AdherenceShift.lean) while retaining the original reference point.

[Baire category](../ZilberPink/AdherencePiece.lean) finds a smaller patch in one piece of the countable cover. [Continuous images](../ZilberPink/AdherenceImages.lean) of countably many sigma-compact spaces suffice. A [coordinate projection](../ZilberPink/AdherenceSlice.lean) with invertible differential and nearby algebraic values isolates a point there. The preceding argument forces **all** its coordinates to be algebraic. The restart can use a different presentation. [Full rank](../ZilberPink/AdherenceSubmersion.lean) and containment in the regular locus germ suffice for the restarted image to fill the germ. Its polynomial relations hold at the original point, which is [generic in the chart](../ZilberPink/AdherenceGeneric.lean). Thus the earlier [separation theorem](../ZilberPink/QCLeaf.lean) applies. The character cover is open, and stabilizer index is constant along paths. This gives the claimed index at the specified mark.

## Specialization and nearby conjugates on curves

These results concern algebraic points, fields, heights and embeddings. They supply no Hodge or Galois trace comparison for the points they produce.

### Varying coefficient fields and prescribed prime ideals

The coprimality restriction can be removed when the extra field has small generators. Write `U = u^δ`. The field E must contain i, have absolute degree at most U and be generated over ℚ by elements of **unnormalized** natural logarithmic height at most U. The chosen prime ideal P of its ring of integers contains a positive rational integer `k ≤ exp U`. For a bounded one-dimensional independent residue coordinate and any exponent `κ > g`, [`LocalPacket.exists_simultaneous_returns`](../ZilberPink/LocalPacketReturns.lean) gives positive ε and δ **before** the index, field and prime. Eventually one value z works at the fine radius simultaneously for every monic integral polynomial cover of positive degree reducing to a power of X modulo P. Its absolute degree budget d and normalized binary height budget h satisfy `d (h + u^ε) ≤ (u^κ)^(1−ε)`. The [packets](../ZilberPink/LocalPacketMass.lean) fix E and z and carry a prescribed lift to each other lift, with normalized mass at least `(h + u^ε) / (cover degree × (u^κ)^(1−ε))` in every sufficiently large number field. There is no bound here on the height of an arbitrary lift.

The [small generators](../ZilberPink/LocalPacketGenerators.lean) give a rational spanning family of algebraic integers with bounds at all embeddings. [Rounding in a rational basis](../ZilberPink/LocalPacketSpan.lean) produces a small element of P outside P². The [Gaussian polynomial rounding](../ZilberPink/LocalPacketTarget.lean) preserves this constant term modulo P². [Conjugate coefficient estimates](../ZilberPink/LocalPacketConjugates.lean) and the [product of root heights](../ZilberPink/LocalPacketHeight.lean) give the strict cost saving. [`low_coefficient_fields`](../ZilberPink/LocalPacketCoefficients.lean) constructs suitable fields containing the coefficients of any fixed finite family of low-height polynomial sequences, even when the supplied ambient fields have further generators of uncontrolled height.

### Plane covers

[Totally ramified plane covers](../ZilberPink/RamifiedPlane.lean) are allowed at the same cost. Write the equation as `F(x,Y)`, with x the projected coordinate. It is monic of fixed positive degree b in Y over the ring of integers of E. The fiber at zero reduces to `Y^b` modulo P. We require `F(x,0)=x q(x)` with `q(0) ∉ P`. This includes [`Y^b = x q(x)`](../ZilberPink/RamifiedPowers.lean) and the example `Y² = x³ − x`. [`exists_radical_returns`](../ZilberPink/RamifiedRadicals.lean) chooses a prime away from a common integral multiple of the linear terms, under a bound on that multiple’s unnormalized logarithmic height. These are conditions on the cover, beyond geometric connectedness.

The [resultant](../ZilberPink/RamifiedProduct.lean) of the Eisenstein approximation polynomial and F, eliminating x, is the product of all specialized fiber polynomials. It is [Eisenstein](../ZilberPink/RamifiedIrreducible.lean) at P. Distinct factors then cannot share a root, so the [field automorphism](../ZilberPink/RamifiedOrbit.lean) taking a prescribed lift to another over the same projected value also fixes that value. This gives [simultaneous packets](../ZilberPink/RamifiedReturns.lean) and [interior arithmetic probes](../ZilberPink/RamifiedProbes.lean) on the one-dimensional inverse sheet. The [low coefficient field and a prime above two](../ZilberPink/RamifiedLowFields.lean) can be chosen from any fixed finite family of low-height equations. The prime conditions on any particular cover still need verification.

### Inert and ramified fibers

An alternative sufficient test is irreducibility of the fiber at zero modulo
the chosen prime. Monicity and constant positive degree in the fiber variable
are required. The proof uses a linear change of the fiber variable when the
first coefficient in the base variable vanishes modulo the residual fiber
polynomial. The derivative of that polynomial survives because the residue
field is perfect. The more general test in
[InertFiber](../ZilberPink/InertFiber.lean) allows multiplicity at one residual
prime factor under additional divisibility and transversality conditions.

[InertTemplates](../ZilberPink/InertTemplates.lean) combines these tests with
the two ramification criteria. In
[InertProbes](../ZilberPink/InertProbes.lean) the chosen sequence and its
positive saving exponent work for every subpower overhead in the covering
degree. If the polynomial degree is at most the relative degree times that
overhead, the lower bound on normalized mass uses only the relative degree.
The packets fix the projected value, coefficient field, and entire presented
tuple. A starting lift and an equivariant presentation are required. The
initial coefficient field and prime data must satisfy the stated subpower
bounds. The residue dimension of the entire input tuple must be one.

Useful declarations in `ZilberPink` include
`Precision.LineApprox.LocalPacket.Plane.Inert.orbit`,
`Precision.LineApprox.LocalPacket.Plane.Datum.Simultaneous.relativePackets`
and
`Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_relative_probes`.

### Mass from several nearby projected conjugates

[ClusterReturns](../ZilberPink/ClusterReturns.lean) removes the bounds on
the coefficient field generators and the prime from a one-variable mass
estimate. Only the degree of the coefficient field is charged. The
projected value can vary inside the specified approximation disk.
The theorem first chooses the saving and a positive field-degree exponent,
then a degree parameter m for the index. For any field and prime data of
the allowed degree, and every sufficiently large N, there are at least N
distinct projected conjugates in the disk. Each has field-degree bound
[E : ℚ] m N. The threshold on N may depend on all of these data.

Rounding in multiples of high powers of two coprime polynomials
accommodates the congruence at the chosen prime. The proof counts
nearby roots through the ratio of Mahler measures on two concentric
circles. An outside root contributes the same factor to both products.
A separate estimate on the unit disk controls sizes at all embeddings.

For every [admissible cover](../ZilberPink/ClusterCovers.lean), start at
any point above any projected conjugate in the cluster. Prescribe one
lift above each conjugate. The normalized mass of the embeddings
fixing E and making one of those prescribed moves is at least
(h + u^ε)/(b k^(1−ε)), with h the projected height bound, b the
specialized polynomial degree and k the fine scale. This estimate works
in any larger number field containing the starting data. The N
distinct projections cancel the extra factor N in the degree bound.
The argument also applies directly to an equation with transitive
specialized fiber and coefficients defined over the indicated field
and projection. It places no height bound on the auxiliary lifts.

Useful declarations in `ZilberPink.Precision.LineApprox.LocalPacket.Cluster`
include `count`, `Data.exists_cluster`, `ConjugateSet.packets` and
`exists_returns`.

### Cyclotomic specialization of a curve

[CycloSpecialization](../ZilberPink/CycloSpecialization.lean) proves the
following form of Hilbert irreducibility. Fix a number field E inside ℂ
and a monic polynomial F in Y over E[T] of positive Y-degree.
Suppose F(T^j,Y) is irreducible for every positive integer j. Then
F(ζ,Y) is irreducible over E(ζ) for every primitive root ζ of
sufficiently large prime order. The threshold depends on F and E.
The theorem concerns just these conductors and this finite compositum.
For the broader context see
[Dvornicich and Zannier, *Cyclotomic Diophantine problems*](https://arpi.unipi.it/handle/11568/112812)
and [Ferretti and Zannier, *Equations in the Hadamard ring of rational functions*, Step 3](https://www.numdam.org/article/ASNSP_2007_5_6_3_457_0.pdf#page=9).

The proof implements the sparse-expression method of Loxton at prime
conductor. Fourier orthogonality bounds the variance of the integral
coordinates of a cyclotomic integer. After rounding their mean, only
a bounded number of coefficients remain. To handle additional
constants, [CycloMoments](../ZilberPink/CycloMoments.lean) expresses one
element as a linear combination of integral traces. A projector
formed from the minimal polynomial of a primitive element singles
out the original embedding. This argument allows the two fields
to intersect. Denominators and the sizes of the conjugates of monic
factor coefficients are bounded uniformly in the conductor.
Simultaneous approximation of the surviving exponents then lifts
a factorization to an identity on a power substitution.

The [unramified criterion](../ZilberPink/CycloUnramified.lean) discharges
the power condition when F is irreducible and F(0,Y) is separable.
More generally, eliminate X from a monic irreducible plane equation
and Q(X) = T R(X), with Q monic irreducible of degree greater than
that of the nonzero R and of the branch test of the plane equation.
An integral shear separates the values above the roots of Q. For a
factorization after substituting T^j, eliminate T from each factor.
Irreducibility of the original plane equation forces it to divide
one of the two elimination polynomials. At zero that factor must
then contain all the distinct roots of the pushed equation. Their
number rules out a nontrivial factorization.

[CycloCover](../ZilberPink/CycloCover.lean) makes the specialization
simultaneous for any finite set of these plane equations. At each
root X of Q − ζR the roots in Y are distinct and are conjugate
under automorphisms of ℂ fixing E and X. There is no bound on the
prime and no congruence hypothesis on the cover.

Useful declarations in `ZilberPink.CycloSpecialization` include
`Primitive.uniform_sparse`, `irreducible_specialization`,
`power_of_separable`, `irreducible_at_prime` and `simultaneous`.

### A strict height saving with simultaneous specialization

In [ConductorReturns](../ZilberPink/ConductorReturns.lean),
`Precision.LineApprox.LocalPacket.Cluster.exists_cyclotomic_returns`
applies to a **single** bounded, moderate projected coordinate with
independent residue at the given scale. Write (k) for the finer
scale. The saving exponent ε and the permitted exponent δ for
growth of the degree of the coefficient field are positive and chosen
before the index. At each sufficiently large index in the ultrafilter,
one may prescribe a number field E inside ℂ containing ℚ(i) and of
degree at most (u^δ), and any finite list of positive-degree monic
irreducible equations over E[X].

The resulting finite set S consists of distinct conjugates over E
within the prescribed fine radius of the target. Its size can exceed
any requested bound. All listed equations have separable transitive
fibers at every point of S. For one equation of degree b, start at
any root above any point of S and prescribe one target root above
each point of S. In every sufficiently large number field the
fraction μ of embeddings fixing E and sending the starting pair
to one of the prescribed pairs satisfies

    h + u^ε ≤ b k^(1−ε) μ.

Here h bounds the absolute logarithmic height of the **projected**
coordinate. The simultaneous assertion concerns the choice of S.
The estimate on μ is for one equation at a time. It has no height
bound on the target roots.

[ConductorModel](../ZilberPink/ConductorModel.lean) constructs the
irreducible pencil required for cyclotomic specialization, allowing
its degree to grow after the list is given. The archimedean
coefficient estimate grows linearly in the exponent after taking
logarithms. [ConductorSet](../ZilberPink/ConductorSet.lean) counts
distinct projections across the primitive-root conjugates over E.
The denominator of the mass estimate grows by the same factor.
Neither the conductor nor the height of a generator of E needs
an upper bound. The intermediate one-index theorem is
`Precision.LineApprox.LocalPacket.Cluster.Data.simultaneous`.

### Full tuples on affine curves

[PacketCurveReturns](../ZilberPink/PacketCurveReturns.lean) gives a
common automorphism transporting **every coordinate** of a prescribed
tuple across any two projections in the cluster. Its input is a
presentation of the allowed sets V(z) of tuples above a single
projected coordinate z. It permits equations with variable leading
coefficient. Two ways of obtaining the presentation are proved.

* In [PacketCurvePrime](../ZilberPink/PacketCurvePrime.lean), the
  vanishing ideal of the pairs (z,v) over E is prime and each
  coordinate satisfies some equation of positive degree over E[z].
* In [PacketCurvePresentation](../ZilberPink/PacketCurvePresentation.lean),
  the tuples form the graph of a holomorphic branch on a connected
  open set, with the same coordinate dependence.

Multiply each coordinate by the corresponding leading coefficient.
All these new functions are integral over E[z]. The finitely many
tests needed are sums of the coordinates weighted by successive
powers of a nonnegative integer. In each fiber some test distinguishes
any given target from every other candidate. Irreducibility over E or
the identity theorem selects a common irreducible monic equation for
each test. The cluster size can be chosen large enough to avoid all
the zeros of the leading coefficients.

Starting with any allowed tuple above one projection, prescribe one
allowed tuple at **each** point of the cluster. The same estimate
for the projected height holds with b any upper bound on the number
of conjugates of the starting tuple over E and its projection. The
product of the original coordinate degrees is one such bound.
The [field degree lemma](../ZilberPink/PacketCurveDegree.lean) uses
restriction of embeddings and the extension of each embedding to
a complex automorphism. The estimate persists upon enlarging the
number field. The allowed sets must be inhabited in order to make
these choices. The presentation alone does not assert this.

Useful names in `Precision.LineApprox.LocalPacket.Cluster.Curve`
include `PrimeOver.presentation`, `presentation_branch`,
`field_of_orbit` and `exists_returns`.

### Fine returns on a one-dimensional inverse sheet

[CoverReturnBranch](../ZilberPink/CoverReturnBranch.lean) proves the
height saving for the **whole** tuple on a fine inverse sheet with
one bounded independent projected coordinate. The field required for
the equations of the branch has subpower degree. Every sufficiently
large index in the ultrafilter admits this field, and every prescribed
extension E up to the permitted degree works as well. For each
projection z in the cluster, write h for a common bound on the
absolute logarithmic heights of the coordinates of the actual
inverse lift. If μ is the fraction of embeddings fixing E and
carrying z and the entire lift to a projection in the cluster and
its lift on the same analytic sheet, then

    h + u^ε ≤ k^(1−ε) μ.

This holds in every number field containing a suitable common
field. [CoverReturnProbes](../ZilberPink/CoverReturnProbes.lean) gives
these packets for an interior representative with the prescribed
marking discrepancy and valid probes throughout the cluster.
The dimension restriction applies to the residue of the **complete
tuple**, including the frame entries. Having a curve as base does
not by itself imply this restriction.

[CoverReturnSheet](../ZilberPink/CoverReturnSheet.lean) also allows
arbitrary extra coordinates in an affine curve presentation. The
mass inequality for a prescribed tuple of extra coordinates charges
a factor b on the right. Here b need only bound their conjugates
over E, z and the point on the inverse sheet. For example, take
the tuples to include the underlying point and its lift on a cover
defined over E. Equivariance and a bound b on the number of points
in the fiber suffice. This assertion permits all choices of target
tuples in the given presentation, so choices projecting to the
desired sheet are allowed. The existence of such choices is required
when using this version. There is no estimate on the heights of
additional cover coordinates. The loss in lifting the projected
height and in adjoining the underlying point is subpower and is
absorbed by halving the saving exponent.

Useful names in `Precision.Locus.MaximalSystem` include
`exists_branch_field`, `exists_branch_returns`,
`fiberBound_of_finite_fiber` and `exists_cover_returns`. The probe
result is
`Coordinates.Variation.ArithmeticPatch.Representative.FineData.exists_branch_probes`.

## Simultaneous approximation on covers and polydisks

### A cover given by an affine variety

[CurveCoverLocus](../ZilberPink/CurveCoverLocus.lean) allows any
nonempty open subset of an affine variety defined by a prime ideal
over E. Its coordinates retain those of the original low locus,
and the parameter is the selected projected coordinate. Require
that all its points project into the low locus, the projection
onto the original tuple has finite fibers of at most b points,
and every point of the chosen inverse branch has a lift. These
are the fields of `FineSheet.AffineCover`. The hypothesis is
compatible with a variety that splits after extending E to ℂ.

For a moderate representative with one bounded independent
projected coordinate, `exists_affine_cover_returns` gives a
nonempty cluster on that branch. Its size can exceed any prescribed
bound. Every lift of every clustered point can be used as the
initial lift, and the target lift at each clustered point can be
chosen independently. With h bounding the heights of the original
tuple, the absolute embedding fraction μ for these choices satisfies

    h + u^ε ≤ b k^(1−ε) μ.

In particular the same height and the same saving work for all
prescribed choices, including choices along different sheets.
The two exponents are chosen before E and the cover. E must
contain ℚ(i) and satisfy the permitted degree bound. There is no
bound on the number, degrees or sizes of the equations for the
cover or the heights of the auxiliary coordinates.

The proof [embeds the function field](../ZilberPink/CurveCoverGeneric.lean)
in ℂ over E to produce a generic complex point of the affine
open. The low locus has [finite projected fibers](../ZilberPink/CurveCoverProjection.lean)
outside a finite set, by the equations of its coordinates. A
transcendental parameter has an infinite orbit under automorphisms
fixing E. It therefore has finite fiber whenever all but finitely
many parameters do. At the generic point, each cover coordinate
has a finite orbit over E and the parameter and hence satisfies a
[polynomial equation](../ZilberPink/CurveCoverOrbit.lean). Genericity
extends the equations to the whole open and proves the required
primality of its vanishing ideal.

This is a coordinate theorem. An application from a geometric
cover requires the corresponding affine description and surjectivity
over the prescribed inverse branch. It does not choose or algebraize
a topological cover.

Useful names include `Specialization.exists_point_of_prime`,
`Precision.LineApprox.LocalPacket.Cluster.Curve.AffineOver.presentation_of_cofinite`,
and `Precision.Locus.MaximalSystem.exists_affine_cover_returns`.

### Allowing a moving, unbounded coordinate

The restriction to a bounded projection is removed in
[`moderate_branch_returns`](../ZilberPink/ProjectPacketBranch.lean)
and [`moderate_affine_cover_returns`](../ZilberPink/ProjectPacketAffine.lean).
Both are in `Precision.Locus.MaximalSystem`. The hypotheses on the
moderate tuple, independence of the **single** projected residue
coordinate, and the scale exponents remain. The affine cover need
only satisfy the fiber conditions outside a finite exceptional set
of projected parameters. The bound b on the number of lifts is
needed only over the selected branch inside the fine disk.

When the parameter has norm greater than one, reverse the two
coprime integer polynomials used for approximation and invert
their nearby roots. This preserves coefficient bounds and
coprimality. The new target has norm at most one. Approximate
in this chart at twice the original logarithmic depth. Moderateness
and independence control the [loss on returning to the original
chart](../ZilberPink/ProjectPacketRadius.lean). Absolute heights
are unchanged by inversion. To transform the curve equations,
[clear the powers of the parameter](../ZilberPink/ProjectPacketWitness.lean)
in relations at a generic complex point. Every clustered point
is algebraic. A prescribed exceptional point of algebraic degree
smaller than the number of clustered conjugates therefore cannot
belong to the cluster. This avoids an arbitrary finite exceptional
set without a uniform complexity bound on it.

These results verify the one-coordinate affine version of the
fine packet estimate with the full underlying tuple height. They
do not give a simultaneous return to a polydisk in several
independent residue coordinates or construct the arithmetic
comparison required at the returned point.

### Shrinking polydisks in arbitrary dimension

[`DiskObstruction.exists_threshold`](../ZilberPink/DiskObstructionThreshold.lean)
applies to any moderate tuple with independent residue coordinates.
For a fixed $\kappa>g$ it supplies $\eta>0$. Eventually, for **all**
$H\ge u^\kappa$, positive integers $m$ and nonzero integral polynomials
$P$ of degree at most $m$ with
$\log\|P\|_{0,1}\le m u^\eta$, one has
$$
-\log\|P\|_{x,\exp(-H)}\le mH/u^\eta.
$$
The norm here is the supremum on the indicated closed polydisk.
The degree may grow arbitrarily along the ultrafilter.

The [induction](../ZilberPink/DiskObstructionStep.lean) follows the
resultant descent of [*Monodromy and algebraic relations among
periods*, Lemma 2.4](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf)
as adapted in EZP §14.1. [Product bounds](../ZilberPink/DiskObstructionProducts.lean)
control the passage to irreducible factors. A small degree in the
first variable permits direct descent via the leading coefficient.
Otherwise the [derivative resultant](../ZilberPink/DiskObstructionResultant.lean)
is nonzero. After translation to the moving center, the first rows
of its [Sylvester matrix](../ZilberPink/DiskObstructionMatrix.lean)
give a gain large enough to dominate the other rows and the
determinant expansion. The argument includes specializations where
the degree drops.

Two consequences are uniform in $u^\kappa\le k\le u^K$ for fixed
$g<\kappa\le K$. [`exists_projective_saving`](../ZilberPink/DiskObstructionProjective.lean)
excludes a loss of $m k^{1-\xi}$ from the maximum coefficient modulus
to the supremum on the polydisk of radius $\exp(-2k\log k)$.
The [height hypothesis](../ZilberPink/DiskObstructionGaussian.lean)
uses a single scaling to Gaussian integral coefficients of modulus
at most $\exp(m u^\xi)$. Lean does not identify this condition with
an adelic projective height. [`no_small_section`](../ZilberPink/DiskObstructionSection.lean)
verifies directly the integral polynomial contradiction used in
the divisor argument of EZP §14.1, for every nonnegative cutoff
equal to one on the inner polydisk.

The exclusion of small sections does not itself produce an
algebraic point or simultaneous packets on a cover. The manuscript
uses arithmetic positivity and simultaneous approximation of heights
for this further step.

### Supporting moments and a common point on a cover

The [integral test](../ZilberPink/DiskMomentsEffective.lean)
for a cutoff $f$ and numbers $v,c$ asks for some $m\ge 1$
and a nonzero polynomial $p\in\mathbb Z[X_1,\ldots,X_d]$
of degree at most $m$ satisfying, for all complex $z$,
$$
|p(z)|\le (1+\|z\|_2^2)^{m/2}\exp(m(c-v f(z))).
$$
If one such test fails, powers and products of polynomials
give a [supporting line](../ZilberPink/DiskMomentsSupport.lean).
There are $M\ge0$ and $0\le\rho\le1$ such that
$v\rho\le M+c$ for **every** affirmative test and equality
holds for the specified failed test.

[`DiskMoments.exists_moments`](../ZilberPink/DiskMomentsLocal.lean)
is unconditional under the moderate independent center and scale
hypotheses above. It gives $\rho>0$ and
$M+u^\xi=2k^{1-\xi}\rho$. The test function $f$ is the average
of a continuous cutoff $\psi$ and its complex conjugate pullback.
The [support of $\psi$](../ZilberPink/DiskMomentsCutoff.lean)
is compact inside the *open* polydisk of radius $\exp(-k\log k)$
with the zeros of **any** prescribed nonzero integral polynomial
removed. A large power of this auxiliary polynomial compensates
for removing that part of the cutoff. The exponent $\xi$ is
independent of the removed hypersurface.

The remaining [`Realizes` hypothesis](../ZilberPink/DiskMomentsRealization.lean)
asks for one algebraic tuple with projected absolute coordinate
heights at most $M$ up to arbitrary tolerance. In the chosen
embedding of the constants, the average of $\psi$ on *each*
listed sheet must reach $\rho/e$ up to the same tolerance.
The denominator counts **all** embeddings. The number $e$ should
bound the absolute degree, including constants. The tests are sets
of tuples. The definition does not assert a cover exists or
satisfies this hypothesis.

The [conditional return](../ZilberPink/DiskMomentsReturns.lean)
uses a single algebraic point, [marks it](../ZilberPink/DiskMomentsPoint.lean)
on any chosen sheet and preserves the bound in all larger data
fields. [`disk_returns_of_realization`](../ZilberPink/DiskMomentsSheet.lean)
lifts the estimate to the full low locus. It supplies a
[subpower bound $D$](../ZilberPink/DiskMomentsDegree.lean)
for every fiber over the fine ball. For an embedded number field
$E\supseteq\mathbb Q(i)$ of degree at most $u^\delta$ it allows
$0<e\le bD[E:\mathbb Q]$. The resulting bound
$h+u^\epsilon\le b k^{1-\epsilon}\mu$ holds for each listed
sheet with the same height budget $h$ for the underlying coordinates.
$\mu$ counts embeddings fixing $E$. The exponents are independent
of the cover degree $b$ and the number of tests.

The arithmetic approximation problem is related to
[Szachniewicz's simultaneous approximation theorem](https://arxiv.org/abs/2306.06275).
Neither its application to these tests on a generically finite
cover nor `Realizes` itself for such covers follows from the
scalar supporting-line argument.

## Specializing a disk distribution on a finite cover

### A probability measure and the product formula

[`Positive.distribution`](../ZilberPink/DiskMeasureWeights.lean)
realizes *every* positive pair of cutoff moments by a conjugation
invariant probability measure $\mu$ on $\mathbb C^d$ and a
nonnegative number $b$ at infinity. They satisfy
$$
M=b+\tfrac12\int\log(1+\|z\|_2^2)\,d\mu(z),\qquad
\rho=\int\psi\,d\mu.
$$
For every nonzero integral polynomial $p$, its zeros have measure
zero, $\log|p|$ is integrable, and
$w_p=b\deg(p)+\int\log|p|\,d\mu\ge0$.
The theorem `exists_distribution` therefore realizes the
strict saving above for arbitrary projection dimension.

The proof [extends the positive functional](../ZilberPink/DiskMeasureExtend.lean)
from a cutoff and constants to bounded continuous tests and applies
the Riesz–Markov–Kakutani theorem. A [tail estimate](../ZilberPink/DiskMeasureCompact.lean)
using the constant polynomial gives total mass one.
[Truncated logarithms](../ZilberPink/DiskMeasureLog.lean)
control the poles before [symmetrization](../ZilberPink/DiskMeasureSymmetry.lean).

The [function field](../ZilberPink/DiskMeasureFractions.lean) is the
fraction field of $\mathbb Z[X_1,\ldots,X_d]$. Almost every $z$
defines an embedding of this entire field into $\mathbb C$.
The [other absolute values](../ZilberPink/DiskMeasureValuation.lean)
come from negative total degree and the orders at normalized
prime factors, including constant primes. For $x\ne0$ only
finitely many orders are nonzero.
[`FunctionField.product_formula`](../ZilberPink/DiskMeasureFormula.lean)
proves that the integrated archimedean log and the logs at the
other places weighted by $b,w_p$ sum to zero.
The [joint affine coordinate height](../ZilberPink/DiskMeasureHeight.lean)
is at most $M$.

[`approximates_iff`](../ZilberPink/DiskMeasureRealization.lean)
identifies `Realizes` exactly with the corresponding approximation
problem for these distributions. Existence of algebraic points
with the simultaneous height and sheet statistics remains a
separate input.

### Extending the distribution to a finite field extension

[`FieldCover.exists_system`](../ZilberPink/DiskLiftSystem.lean)
lifts the preceding distribution to **any finite extension** $L$
of the rational function field $K$. At almost every complex
point it lists every embedding extending the evaluation of $K$
exactly once. The [enumeration is measurable](../ZilberPink/DiskLiftMeasurable.lean)
simultaneously for all elements of $L$. The proof sorts a tuple
of embeddings by a Borel real key and uses Lusin–Souslin on the
resulting injective projection. Each [individual log is integrable](../ZilberPink/DiskLiftIntegral.lean)
by Cauchy's polynomial root bound applied to an element and its inverse.

Over a nonarchimedean place the proof uses
[an algebraically closed valued field](../ZilberPink/DiskLiftClosedField.lean).
Embeddings into it give a list of absolute values **with multiplicities**.
[Almost all finite places](../ZilberPink/DiskLiftFinite.lean)
give value one on any given nonzero element at every lift.
At every base place the product over the list is the absolute
value of the field norm. This gives the
[product formula on $L$](../ZilberPink/DiskLiftSystem.lean).

[`System.moment_lower`](../ZilberPink/DiskLiftMass.lean)
counts only embeddings inducing the specified inclusion of the number
field of constants. For any Borel sheet admitting such a lift above
every generic point in the cutoff region, the normalized weighted
mass is at least $\rho/[L:K]$. The same distribution works for
every sheet. [Algebraic extension of fraction fields](../ZilberPink/DiskLiftGeneric.lean)
ensures that evaluation of the coordinate ring over a generic
point extends to the whole field. The embedding lists describe
a distribution of complex points. The arithmetic problem still
requires one algebraic specialization and control of its conjugates.

### Obtaining the extension from affine equations

[`Affine.exists_field`](../ZilberPink/DiskCoverDegree.lean) constructs
the extension for a complex affine prime, an embedded number field
$E$, and a coordinate projection. Assume the projection covers a
nonempty open parameter region and that at most $D$ tuples above
each parameter in it have exactly the prime's polynomial relations
over $E$. The resulting degree over the rational function field
is at most $D[E:\mathbb Q]$. If the affine prime is defined by
equations over $E$, a bound on the complex fibers suffices. Without
this definability, the count must include tuples on other
components with the same relations over $E$.

The proof [chooses a generic point](../ZilberPink/DiskCoverLocus.lean)
inside the prescribed region and counts embeddings fixing its
projection and the constants. Finitely many such embeddings
[force finite degree](../ZilberPink/DiskCoverFinite.lean) by translating
any transcendental coordinate and extending the embeddings of each
finite subextension. [Restriction to the constants](../ZilberPink/DiskCoverCount.lean)
accounts for the factor $[E:\mathbb Q]$.
[`Affine.Projects.moment_lower`](../ZilberPink/DiskCoverLift.lean)
then gives the mass bound for any Borel test meeting the prime
above each parameter of the cutoff region.

### Recovering all sheet statistics from ordinary tuple heights

[`Heights.realizes_of_samples`](../ZilberPink/DiskHeightRealization.lean)
reduces the simultaneous point and sheet approximation problem to
[`Heights.Samples`](../ZilberPink/DiskHeightComparison.lean).
Given finitely many tuples of ring elements containing one, and
a tolerance, this asks for one homomorphism to a number field on
which their normalized projective heights approximate the heights
in the constructed system. [`arithmetic_eq`](../ZilberPink/DiskHeightTuple.lean)
identifies the arithmetic heights with Mathlib's `Height.logHeight`
divided by the absolute field degree. The arithmetic input mentions
no cutoffs, archimedean neighborhoods or sheets.

Here is why tuple heights can specify a neighborhood.
Let $t_v$ be the local log height of a tuple containing one at
place $v$. Adjoining the entry 2 and subtracting $t_v$ gives
$\max(\log^+|2|_v-t_v,0)$. This is zero at every nonarchimedean
place. At a complex embedding, the tuple can test proximity to
any point by scaled differences from Gaussian rationals. Finite
tests also distinguish the chosen embedding of the constants
among the embeddings fixing $i$. Taking maxima and rational
multiples still gives a normalized
[difference of two tuple heights](../ZilberPink/DiskHeightProbe.lean).

An open sheet test paired with its complex conjugate admits a
[monotone sequence](../ZilberPink/DiskHeightSequence.lean) of such
lower bounds. [Dominated convergence](../ZilberPink/DiskHeightIntegral.lean)
reduces the desired accuracy to finitely many tuples. [Both orientations](../ZilberPink/DiskHeightSheets.lean)
contribute in the lifted system. They have equal arithmetic
averages, so the marked lower bound remains $\rho/[L:K]$.

[`Affine.realizes`](../ZilberPink/DiskHeightCover.lean) applies this
to finitely many relatively open tests, an embedded number field
containing $i$, and a prime satisfying the generic fiber bound.
The open neighborhoods must select the desired sheets among **all**
points solving the contracted equations in the test region.
Its `HeightSampling` input asks for tuple height approximation
on the coordinate ring over the constants for a lifted system
for each base distribution.

For a moving low locus,
[`exists_fiberSupport`](../ZilberPink/DiskFineFields.lean) constructs
a number field of subpower degree controlling both the fiber
size and the local inverse among all tuples satisfying the
relations over this field. The field need only contain the
coefficients of the selected chart equations and of one
dependence relation per coordinate. A
[`FineSheet.Cover`](../ZilberPink/DiskFineRealization.lean) specifies
a prime above the base, the number $b$ bounding its generic
fibers, and open neighborhoods selecting the individual lifts.
The cover may be chosen over any field containing the constructed
field and satisfying the stated degree bound.
[`disk_returns_of_heightSampling`](../ZilberPink/DiskFineReturns.lean)
gives the strict saving $h+u^\epsilon\le b k^{1-\epsilon}\mu$
on every listed sheet at the same specialization. The exponents
are independent of the number of sheets, auxiliary dimension
and cover degree. This result allows arbitrary projection
dimension and is **conditional on height sampling and the cover data**.

The relevant theorem in the literature is
[Szachniewicz, Theorem B and Claim 3.2.16](https://arxiv.org/pdf/2306.06275#page=43).
It concerns simultaneous approximate solutions to height equations
and exact solutions to polynomial equations over globally valued
fields. See also the [height and adelic descriptions](https://arxiv.org/pdf/2409.04570#page=3)
by Ben Yaacov, Destic, Hrushovski and Szachniewicz. These theorems
are not imported as axioms. The Lean reduction does not prove
the general arithmetic specialization theorem.

### A sufficient arithmetic specialization theorem

[`Adelic.lifted`](../ZilberPink/DiskAdelicCurve.lean) puts the complex
and discrete sheets of the finite extension on one space of places.
On the complex part each embedding has weight one over the extension
degree. On the discrete part the analogous weights are multiplied by
the mass of the base place. Where the complex embeddings are
undefined, a null set, an absolute value from the fiber over infinity
is used. The absolute values are measurable, the log of every
nonzero field element is absolutely integrable, the product formula
holds, and the height of two is the natural logarithm of two.
`Adelic.tuple_eq` identifies the heights used for the tests with
the integral of the log of the largest absolute value in the tuple.

[`Adelic.RationalSpecialization`](../ZilberPink/DiskAdelicSpecialization.lean)
asks for a simultaneous approximation by a number field. The input
consists of such a normalized adelic curve on a finite extension of
ℚ(t₁,…,tₙ), finitely many rational polynomial equations with a
solution in that field and finitely many polynomial tuples each
containing 1. The output satisfies all the equations exactly and
approximates each tuple height within a prescribed positive error.
The number-field heights are divided by the absolute degree.
The statement allows the number field to depend on the tests.
It is a restricted specialization problem of the kind treated by
[Szachniewicz, Theorem B and Claim 3.2.16](https://arxiv.org/pdf/2306.06275#page=43).
For the adelic and height formulations see
[Ben Yaacov, Destic, Hrushovski and Szachniewicz](https://arxiv.org/pdf/2409.04570#page=3).

The Lean proof presents the affine ring by finitely many polynomial
generators and relations over ℚ, then obtains all requested samples
from this one hypothesis. Consequently
[`Locus.MaximalSystem.disk_returns_of_specialization`](../ZilberPink/DiskAdelicReturns.lean)
gives the simultaneous strict savings under the same sheet and
degree conditions as the height-sampling version. The specialization
theorem itself remains an explicit premise. No result from either
paper is imported as a Lean axiom.

### Bounded Hilbert points and unconditional coarse packets

[`BoxHilbert.solve`](../ZilberPink/BoxHilbertPoint.lean) simultaneously
specializes finitely many monic irreducibles over E[T₁,…,Tₙ], preserving
their irreducibility over one number field containing E. It also
avoids any finite list of nonzero polynomials in the parameters.
Every parameter is integral with all conjugates of modulus at most
two. E is any embedded number field. The degree of the specializing
field can grow without bound.

In one variable use the [cyclotomic specialization](../ZilberPink/CycloCover.lean)
proved by the method of
[Dvornicich and Zannier](https://arpi.unipi.it/handle/11568/112812).
Take Q to be the minimal polynomial over E of a root of unity of
sufficiently large prime order. Perturb Q by another root of unity.
All the roots of each conjugate of Q have modulus one. At a root
of the perturbed polynomial, the product of the distances to the
roots of Q is one. This gives the uniform bound of two.

The passage to several variables uses [interpolation](../ZilberPink/BoxHilbertStep.lean).
On a fixed rational grid in one variable, each monic divisor after
specialization comes from a finite list over the original ring. The
degree in the grid variable of any factor is bounded by the degree
of the equation in that variable. Interpolation therefore gives
finitely many possible factors before specialization. Distinguishing
their products from the original equation by nonvanishing tests
preserves irreducibility. This argument works with varying target
fields and is applied inductively.

[`BoxHilbert.Box.returns`](../ZilberPink/BoxHilbertReturns.lean) uses a
coordinate projection of a complex affine prime. The parameters run
over a translated, scaled polydisk with center and scale in E. One
arbitrary nonzero exceptional equation over E may be deleted. Above
the polydisk, d must bound the number of tuples with the full
contracted relation ideal over E. The proof counts field embeddings
at a generic fiber and specializes enough integer combinations of
the coordinates to separate all solutions. At that specialization
they are conjugate over the parameter field.

One can choose a marked point on any prescribed subset projecting
onto the region. **Every** such subset then receives a packet of
embeddings of that point fixing E with absolute mass at least
1/([E:ℚ] d). This holds after further field extension. The bound in
base-two units on each projected height is the sum of the bounds on
the center and scale plus two. The [dyadic version](../ZilberPink/BoxHilbertBall.lean)
costs 5m+13 where 2/2ᵐ is smaller than the radius and 2ᵐ exceeds
the moduli of the center coordinates by at least one. It assumes
E contains i.

For a moderate gap tuple at exponent zero,
[`MaximalSystem.exists_coarseBox`](../ZilberPink/BoxHilbertBand.lean)
fits an analytic sheet with subpower budget D inside any prescribed
displacement exp(−r) for subpower r.
[`CoarseBox.returns`](../ZilberPink/BoxHilbertCoarse.lean)
gives height at most D(5D+14) on the underlying tuple and inverse
packet mass at most [E:ℚ] bD on every designated lift, assuming the
specified maps, generic fiber bound b and lifts of the sheet. Thus
for subpower [E:ℚ] the height and the inverse mass divided by b are
subpower. There is no bound here on heights of auxiliary cover
coordinates or on the degree of the chosen point.

For general g and a disk of exponent κ > g,
[`MaximalSystem.box_returns`](../ZilberPink/BoxHilbertUniform.lean)
permits any **larger** cost exponent η > κ. This does not give the
strict saving at that radius. The exponent-zero theorem also does
not find a moderate gap tuple on every prescribed sector of a
varying locus. These are distinct requirements in the fine and
coarse returns of the source's §14.2.

## Application to monodromy levels

The [punctured-line result](LEAVES.md) constructs the tangent frame from the differential equation for monodromy, and proves that the arithmetic closure of the slice image equals the closure of the full projected level germ. The [marked transport criteria](PATCHES.md) address the existence of a suitable starting presentation. On a one-dimensional arithmetic relation locus, an uncountable germ of parameters supporting the transport suffices, independently of connection descent.
