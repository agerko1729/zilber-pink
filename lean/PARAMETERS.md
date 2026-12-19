# Quantitatively separated parameters

Lean proves that every open coordinate polydisk contains a separated point. On a parametrized leaf with a regular tangent frame and a regular image map, it finds parameters with separated images arbitrarily close to an algebraic starting point. This gives the separation assertion of [§6.3 of the manuscript](../main.tex) in fixed affine coordinates. The namespace is `ZilberPink.Separation`.

## Which polynomials are tested?

Fix affine coordinates and a set $S\subseteq\mathbb C^d$. At each natural number $M$, [`affineTests d M`](ZilberPink/QPHeight.lean) includes every polynomial obtained from a polynomial $q$ over a number field $K$ by an embedding into $\mathbb C$ such that

$$
\deg q\le M,\qquad [K:\mathbb Q]\le M,\qquad
\frac{\operatorname{logHeight}_K(1,(q_\alpha)_{\alpha\in\operatorname{supp}q})}{[K:\mathbb Q]}\le M.
$$

Here $q_\alpha$ are the nonzero coefficients and $\deg$ is total degree. The logarithm is natural. Including $1$ bounds the scale of the coefficients. Each test has one common coefficient field, which may vary between tests.

[`SeparatedOn S y`](ZilberPink/QPHeight.lean) requires $y\in S$ and integers $c,M_0\ge0$ such that for **every** $M\ge M_0$ and **every** test $p$ at that scale,

$$
(\exists x\in S,\ p(x)\ne0)\quad\Longrightarrow\quad |p(y)|\ge\exp(-M^c).
$$

The definition implements the test in [§6](../main.tex) with Mathlib’s number field height. Rounding the exponent up to a natural number weakens the lower bound for $M\ge1$. The proof uses a larger list, [`ZilberPink.Precision.tests`](ZilberPink/HeightTests.lean), with individual base-two heights at scale $2M$. `affineTests_subset` proves the inclusion needed for counting. The results use fixed coordinates throughout. They do not establish invariance under a change of affine embedding. [`SeparatedOn.eq_zero_iff`](ZilberPink/QPGeneric.lean) proves that every polynomial over the algebraic numbers vanishing at $y$ vanishes on $S$.

## Open polydisks

[`exists_separated`](ZilberPink/QPTests.lean) gives a point $y$ arbitrarily close to any prescribed tuple. [`Separated.joint_logHeight`](ZilberPink/QPHeight.lean) gives the exponent $22+10d$ for all nonzero tests. `Separated.integer_bound` gives a constant $C$ depending on $y$ such that, for all natural numbers $D,H$ and every nonzero integer polynomial of degree at most $D$ with coefficients of magnitude at most $2^H$,

$$
|p(y)|\ge \exp\bigl(-(C+D+H)^{21+10d}\bigr).
$$

[The induction](ZilberPink/QPSeparated.lean) chooses coordinates one at a time, controlling the leading coefficient and avoiding small disks around roots. The polydisk argument alone gives no control over restrictions to a lower-dimensional analytic leaf.

## Regular images of leaves

Fix maps $g\colon\mathbb C^d\to\mathbb C^n$ and $F\colon\mathbb C^d\to\mathbb C^m$. Only their germs at zero matter. Here $g$ parametrizes the **source leaf** and $F$ is the composite with the manuscript's map to the parameter space. [§6.3](../main.tex) uses the letter $g$ for the latter map.

[`Curve.TangentFrame.exists_separatedOn_closure`](ZilberPink/QCLeaf.lean) has the following hypotheses.

* $g$ is holomorphic at $0$, and each coordinate of $g(0)$ is algebraic over $\mathbb Q$.
* $Dg(0)$ is injective. There is an $n\times d$ matrix $V(t)$ whose columns span a space containing the range of $Dg(t)$ for every $t$ sufficiently near $0$.
* Each entry of $V(t)$ and each coordinate of $F(t)$ is [a ratio of two polynomials in $g(t)$](ZilberPink/RegularRelations.lean) with algebraic coefficients and denominator nonzero near $0$.

Let $S$ be the common zero set in $\mathbb C^m$ of every polynomial over $\overline{\mathbb Q}$ vanishing on $F$ near $0$. **For every neighborhood $U$ of $0$, some $t\in U$ satisfies `SeparatedOn S (F t)`.** For a prescribed $S$, `TangentFrame.exists_separatedOn` requires $F(t)\in S$ near $0$ and that every such relation vanish on $S$. The theorem allows a critical point of the image map and a zero-dimensional image.

[Independent rows of $V$](ZilberPink/QCReparam.lean) give local coordinates on the source leaf. In those coordinates the derivatives of $g$ and of the [adjoined graph of $F$](ZilberPink/QCRegularImage.lean) are regular in the augmented tuple. For small rational $r>0$ the proof uses the arc

$$
z_i(t)=r\bigl(\exp(-t^{d+1}-t^{i+1})-1\bigr),\qquad 0\le i<d.
$$

[The arc and its limit](ZilberPink/QCCurve.lean) fit in any prescribed neighborhood of $0$ along the positive real ray and a sector around it. The common exponent $t^{d+1}$ separates Taylor degrees. Within each degree the other exponents [distinguish monomials](ZilberPink/QCRates.lean). An analytic relation on the arc therefore [vanishes on the chart](ZilberPink/QCDense.lean). Adjoining time and the exponential coordinates gives a [rational differential equation](ZilberPink/QCExtended.lean). This implements the idea of §6.3 with a different arc and avoids a separate lift of the image arc.

## Multiplicity and separation along a trajectory

Let $\gamma$ be a holomorphic curve germ $(\mathbb C,0)\to\mathbb C^n$ [solving a polynomial differential equation](ZilberPink/QTTrajectory.lean). [`Follows.multiplicityBound`](ZilberPink/QJTrajectory.lean) gives constants $C,a$ such that for **all** complex polynomials $P$ with $P\circ\gamma$ nonzero as a germ,

$$
\operatorname{ord}_0(P\circ\gamma)\le C(1+\deg P)^a.
$$

[The radical bound](ZilberPink/QKRadical.lean) puts $q^{(D+2)^{4^n}}$ in any ideal generated in degrees at most $D$ whenever $q$ belongs to its radical. Applying it to ideals of successive derivatives forces [strict increases of prime height](ZilberPink/QJDrop.lean) until a nonzero derivative occurs, with [polynomial growth in the degree](ZilberPink/QJCost.lean). This proves the estimate needed here. The sharper bound cited in §6.3 from Gabrielov, Theorem 2(i), is outside this result. For affine-linear fields, [`Follows.order_affine_lt`](ZilberPink/QTAffineField.lean) gives the strict upper bound $(1+\deg P)^n$.

For separation, assume the starting point and the field coefficients are algebraic. Let $u$ be a coordinate projection of $\gamma$.

1. [`Follows.taylor_lower`](ZilberPink/QTCoefficient.lean) gives, for each natural $b$, some $c\ge b$ such that for all sufficiently large $M$, every test $p$ and every $v\le M^b$, each nonzero coefficient $(p\circ u)^{(v)}(0)/v!$ has magnitude at least $2^{-M^c}$. This uses the differentiation argument of §6.3, with [common denominators and bounds on conjugates](ZilberPink/QTIterate.lean).
2. Suppose $u$ lies locally in $S$ and every algebraic polynomial relation on its germ vanishes on $S$. [`Follows.testJetBound`](ZilberPink/QTOrder.lean) and the multiplicity bound control the first nonzero Taylor coefficient. [`exists_on_arc`](ZilberPink/QPArc.lean) finds a single parameter for all sufficiently large scales by Cauchy's inequality, [divided differences](ZilberPink/QPDivided.lean) and [Borel–Cantelli](ZilberPink/QPDisks.lean).
3. If $u$ also lies locally in $T$, [`Follows.closure_separatedOn_of_dense`](ZilberPink/QJTrajectory.lean) puts $u(0)$ in the ordinary closure of points in $T$ separated on $S$. `FollowsRational.closure_separatedOn_of_dense` allows a common denominator nonzero at the initial point.

## Scope

The leaf theorem supplies the dense trajectory, its multiplicity bound and the separated parameter. Applying it to the Hodge locus in [§§6.2–6.3](../main.tex) still requires the leaf chart, the regular tangent and image data, the algebraic starting presentation and the identification of the image germ's algebraic closure with the desired parameter space. The [propagation argument](#propagation-at-a-generic-complex-parameter) handles the algebraic closure step. Constructing the presentations and transporting the arithmetic fundamental group action remain open.

## The auxiliary curves in §7.1

[§7.1 of the manuscript](../main.tex) applies the character argument of §3 to the parameter problem of §6. It uses the fine and coarse sheets in [OpenAI, *Monodromy and algebraic relations among periods*, §4.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1668-L1778). The results below start with plane equations and a marked root tuple. The prior construction of those data with the required congruence is still open in Lean.

### Specialization and deletions

[Slice.value](ZilberPink/ParameterSlice.lean) identifies a polynomial in the root, the parameter and $d$ more coordinates with a plane equation after fixing the last $d$ coordinates. [Slice.small](ZilberPink/ParameterSliceCost.lean) uses the arithmetic test of [the affine guide](AFFINE.md) and bounds on the fixed coordinates. It gives polynomial bounds for the bidegree, the field degree, the logarithm of a common denominator and the logarithms of conjugate sizes. The exponent can depend on $d$. These bounds suffice for the later subpower limit. They do not assert the sharper asymptotics in the manuscript.

Call the common bound $k$. [Clearing a tuple](ZilberPink/ParameterTuple.lean) gives bounds on projective field height. The [discriminant estimate](ZilberPink/ParameterDiscriminant.lean) uses the determinant of the modified Sylvester matrix. Expansion by rows gives polynomial bit bounds. There are at most $k+2k^2$ distinct [deletions](ZilberPink/ParameterBranch.lean) from the leading coefficient and the discriminant of one equation. For a covering we require positive degree and nonzero discriminant **after** specialization. The empty root multiset of the zero polynomial would not justify removing only finitely many values. A [Bézout identity](ZilberPink/ParameterSeparable.lean) proves constant degree and separability off the deletions.

### The component through the center

[System](ZilberPink/ParameterRootSpace.lean) takes $n$ equations and a finite set of deleted values containing all the required deletions. Over the remaining plane, the usual topology on the [space of tuples](ZilberPink/ParameterSystemCover.lean) gives a covering. The size of the full fiber is exactly the product of the degrees. The path component through a prescribed tuple covers the whole remaining plane with degree at most $k^n$.

Simple roots give holomorphic local coordinates. [Analytic continuation](ZilberPink/ParameterRootIdentity.lean) propagates polynomial equations from a neighborhood of the marked tuple throughout the component. Its vanishing ideal is prime. [Classical connectedness of the principal open](ZilberPink/ParameterRootAlgebraic.lean) in the zero locus gives the reverse inclusion, so this principal open consists of exactly the chosen component. [System.curveModel](ZilberPink/ParameterCurveModel.lean) constructs a smooth irreducible model of dimension one. Its classical points are homeomorphic to the component, with the specified parameter and root coordinates. No degree or height bound for equations isolating this component is used.

Choose indices for the sites and inverse pairwise differences. [Labels](ZilberPink/ParameterGapSystem.lean) asks for each inverse relation as a **germ** at the center. Equality at the center alone would not suffice. The relations continue and give distinct holomorphically varying sites with the required equation bounds everywhere on the component.

### Invariance on the curve and finite orbit on its image

[SmallTest](ZilberPink/CharacterRootPrecision.lean) lists the bounds on the equations, additional deleted values, marked parameter and initial energy. It also requires a positive character with integral realization. For fixed rank and fixed numbers of equations and sites, [the precision bound](ZilberPink/ParameterSmallBudget.lean) works eventually whenever the integer bound $k$ is subpower in $m$. This means that $k^a\le m$ eventually for each fixed natural number $a$ as $m\to\infty$.

The two energy bounds, positivity and trace realization follow [uniformly near one positive integral character](ZilberPink/CharacterEnergyNear.lean). Being near here means transport by a small smooth change of pointed plane with smooth inverse. This condition holds on a neighborhood in the character cover. The proof compares the two infima within a factor of two.

[The lifting and image theorems](ZilberPink/CharacterSmallImage.lean) give integral invariance from invariance modulo $2^m$ under the stated bounds. They use [the reciprocal-energy inequality](ENERGY.md#the-reciprocal-sign-for-the-whole-energy-infimum). The image theorem uses a regular map from the curve into a smooth model. The pointed planes on the curve must agree with the pullback of the family on the target. The orders of the sites may differ.

The configuration in that construction uses an auxiliary base point. For a prescribed moving section, [a second lifting theorem](ZilberPink/CharacterPrescribedMark.lean) controls the section as an extra site, including its inverse differences from the punctures. The controlled coordinates may include more points. [Local separation](ZilberPink/CharacterIncludedSites.lean) identifies each continuous puncture label with a single holomorphic branch. The height bound then gives [stabilizer equality](ZilberPink/CharacterMarkedSubset.lean) directly for the given mark.

[Continuation into a closed affine chart](ZilberPink/RootChartContinuation.lean) constructs a regular map on the component if polynomial coordinate formulas land in that chart on the marked germ. The proof uses all the chart equations. This step leaves open the arithmetic construction of a germ with the required bounds and congruence.

On a [smooth open of the image closure](ZilberPink/ParameterImageCore.lean) the source can be restricted to give a surjective regular map. [Dominance gives finite index](ZilberPink/MultisectionIndex.lean) on fundamental groups. The initial character can be transported by arbitrarily little on the source to give a finite orbit on this open. The bound is the index, which need not be uniform. [For a nonconstant map](ZilberPink/ParameterImageCurve.lean) the image closure has dimension one. This result does not give finite orbit on the entire parameter base.

## Propagation at a generic complex parameter

[PropagationData](ZilberPink/AdherenceDatum.lean) is a local test in an affine chart of the actual parameter base. A label in the character cover specifies both a parameter and a marking. If the parameter is generic over the algebraic numbers and the following data exist, the stabilizer of its integral character has finite index.

1. An analytic parameter locus through the given point.
2. A [countable cover](ZilberPink/AdherencePropagation.lean) with an arithmetic presentation of the leaf at regular algebraic points where a single piece contains the whole locus germ.
3. [Approaching maps and twist tests](ZilberPink/AdherenceIsolation.lean) at each nearby locus point with a nonalgebraic coordinate.
4. Finite orbit **on the whole base** for nearby marked characters at separated parameters of the locus.

[Section 6 of the manuscript](../main.tex) proposes Hodge-theoretic constructions for these data. **Lean has not constructed them in general.** In particular, the finite orbit on an open of a curve image proved conditionally above need not be a finite orbit on the whole base.

### The same witness for every twist

Keep fixed the coordinates of the test point that are already algebraic. On a closed set fixing them, assume the joint value of a family of continuous functions detects membership in the locus locally. The point is approached by maps from connected smooth models. In the marking neighborhood their values lie in the closed set, and each function is locally constant along each source there. The values can differ from one source to the next.

[Local path connectedness](ZilberPink/AdherenceTwists.lean) gives joint local constancy even for uncountably many tests. A [nonconstant regular map in an affine chart](ZilberPink/AdherenceCoordinates.lean) has a coordinate whose image omits only finitely many values, so it leaves every compact ball. The [image of the compact boundary](ZilberPink/AdherenceExit.lean) in the Hausdorff product of test values is closed. It contains the values of the approaching points and therefore the value at the reference point. One other point has all the required values simultaneously. This rules out isolation on every coordinate slice defined by algebraic constants.

### Preserving genericity

The [regular patch theorem](ZilberPink/AdherenceRegular.lean) holds at **every** point of a local analytic zero set. In any neighborhood there is a regular chart for the full germ at a nearby point. Any analytic subset of the neighborhood that contains this chart germ contains the original point. The proof uses a finite Weierstrass projection, induction on the ambient dimension and holomorphic branches over a generic parameter. A [single fixed window](ZilberPink/AdherenceTests.lean) works for every test subset. The patch can be [recentered](ZilberPink/AdherenceShift.lean) while retaining the original reference point.

[Baire category](ZilberPink/AdherencePiece.lean) finds a smaller patch in one piece of the countable cover. [Continuous images](ZilberPink/AdherenceImages.lean) of countably many sigma-compact spaces suffice. A [coordinate projection](ZilberPink/AdherenceSlice.lean) with invertible differential and nearby algebraic values isolates a point there. The preceding argument forces **all** its coordinates to be algebraic. The restart can use a different presentation. [Full rank](ZilberPink/AdherenceSubmersion.lean) and containment in the regular locus germ suffice for the restarted image to fill the germ. Its polynomial relations hold at the original point, which is [generic in the chart](ZilberPink/AdherenceGeneric.lean). Thus the earlier [separation theorem](ZilberPink/QCLeaf.lean) applies. The character cover is open, and stabilizer index is constant along paths. This gives the claimed index at the specified mark.
