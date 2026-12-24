# Testing Hodge rank on curves

There are two different choices of curves. The first counts divisors in a **fixed** variation. The second preserves the generic group of **every** variation up to a given rank, at a fixed point. For an arbitrary variation, bounding the heights of all maximal atypical members remains open.

## Counting divisors

Let $S$ be a smooth irreducible complex quasi-projective model, $V$ a polarizable integral variation of pure Hodge structure, and $a(Y)$ the dimension of the generic Mumford–Tate domain on an irreducible closed $Y$. A divisor here is irreducible, of codimension one in $S$.

For every $\varepsilon>0$ there is a constant $C(V,\varepsilon)$ such that for all $H\ge1$,

$$
\#\{Z\text{ a divisor} : a(S)-a(Z)\ge2,\ D(Z)\le H\}\le C(V,\varepsilon)H^\varepsilon.
$$

[The two versions](../ZilberPink/Slicing/Count.lean) use either the least clearing denominator of the full Lie projector or the [intrinsic tensor height](PROJECTOR-HEIGHT.md) for $D$. These are counts of distinct subvarieties. There is no assumption on the period dimension, properness, arithmeticity, simplicity or fixed part. If every nonzero rationally simple monodromy ideal has level at least two, [loss one is impossible](../ZilberPink/Slicing/Atypical.lean), so the estimate covers every special divisor.

At a domain level containing monodromy, if the period map is proper, [the same estimate](../ZilberPink/Slicing/Atypical.lean) holds for **all atypical divisors**. Its constant may depend on the level. The period-defect inequality implies loss at least two because full period dimension would force full orbit dimension. The inverse image of the singular locus of the period image is proper and Zariski closed. It contains only finitely many divisors.

### Why finitely many curves suffice

1. A divisor with strict rank loss is special. It is therefore one of a countable family. No other proper special subvariety contains that divisor.
2. Choose coordinates giving a local projection of the divisor onto an affine space of the same dimension. Append one coordinate giving local coordinates on the base. There are finitely many choices of the chart and these projections. For each choice, [one common complex fiber](../ZilberPink/Slicing/Coordinates.lean) meets every eligible divisor in the good part of the chart, off all the other proper special subvarieties. This uses dominance, the dimension drop on proper closed subsets and avoidance of countably many such subsets.
3. A [curve component](../ZilberPink/BKUCutCurveFiber.lean) of that fiber through the intersection point leaves the divisor. If its generic rank were smaller than $a(S)$, its special closure would pass through the point and hence equal the divisor. The same avoidance argument gives point rank $a(Z)$. [The resulting assignment of points to divisors is injective](../ZilberPink/Slicing/Sections.lean).
4. These curves are fixed **before** the cutoff is chosen. The divisor’s full projector gives a loss certificate at its assigned point with no increase in denominator. Add the [curve bounds](COUNTING.md) on smooth open pieces and the finite omitted sets. The polynomial comparison of denominator and tensor height gives the second estimate.

For context, [Urbanik, Theorem 1.10](https://arxiv.org/pdf/2512.04491#page=4) bounds a sum of geometric degrees for isolated period-zero members when the generic adjoint group is $\mathbb Q$-simple. [Baldi, Klingler and Ullmo, Theorem 3.1](https://arxiv.org/pdf/2107.08838#page=6) describes the closure of the positive-period atypical locus and includes a splitting alternative. The divisor estimate above does not invoke either theorem.

## Finiteness without a cutoff

Suppose a principal open $\{p\ne0\}$ in affine space maps regularly and dominantly to $S$. Suppose that every regular pullback of $V$ to a punctured complex line has finitely many points of orbit loss at least two. This is equivalent to [`Variation.FiniteOnLines`](../ZilberPink/RationalCurves/Unirational.lean) by the [curve criterion](../ZilberPink/RationalCurves/Line.lean).

Then **all** divisors of loss at least two are finite in number. The [cut curves on the principal open](../ZilberPink/Slicing/Lines.lean) are dominated by punctured lines. The omitted points form finite sets. Over a fixed dense open of the target, [every divisor lifts](../ZilberPink/Slicing/Applications.lean) to a divisor dominating it, with the same loss. Only finitely many target divisors miss that open.

The following [punctured-line theorems](RATIONAL-CURVES.md) discharge the hypothesis. Each list of summands has a single pure weight. A moving summand means one with positive period dimension.

| Variation | Monodromy condition | Proof on lines |
| --- | --- | --- |
| Sum with moving summands of rank at most two | None | [`rank_two_on_lines`](../ZilberPink/RationalCurves/RankTwo.lean) |
| Each simple complex ideal of the moving Lie algebra is rational and three-dimensional | The moving monodromy is neat or generated by unipotents | [`TernaryIdeals.on_lines`](../ZilberPink/RationalCurves/Ideals.lean) |
| Sum with each moving summand contributing at most one monodromy orbit dimension | Joint monodromy is neat or generated by unipotents | [`small_domains_on_lines`](../ZilberPink/RationalCurves/SmallDomains.lean) |

At a domain level containing monodromy with proper period map, [`BKU.unirational_divisors`](../ZilberPink/Slicing/Applications.lean) therefore gives finiteness for both atypicality tests, with **no bound on the joint period dimension**.

For any such proper map, once atypical divisors are finite and the period image has dimension at most two, **all positive-period atypical members are finite in number**. Indeed the source codimension of each special subvariety is [at most its period codimension](../ZilberPink/DomainGeometry.lean). [`BKU.period_two_iff_height`](../ZilberPink/Slicing/Applications.lean) identifies the remaining estimate exactly. One must bound the intrinsic heights of maximal atypical members of period dimension zero and source codimension two. They are points on a surface and can have positive dimension on a larger base.

## Curves through a prescribed point

Fix a smooth irreducible base $S$, a point $x$ and a rank bound $R$. [`FlagJets.exists_curve`](../ZilberPink/FlagJets/Pointed.lean) constructs **one** smooth irreducible pointed curve $(C,c)$ and regular map $f:C\to S$ with $f(c)=x$. It is nonconstant if $\dim S>0$. Simultaneously for every integral variation as above of rank at most $R$, the following agree for $f^*V$ at $c$ and $V$ at $x$.

- The generic Mumford–Tate groups in these markings.
- The generic Hodge orbit dimensions.
- The Lie algebras of algebraic monodromy.

When the coordinate model is stable over $\overline{\mathbb Q}$ and $x$ is defined over that field, the curve and mark have the same properties and the map is equivariant under $\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$. There is no Galois comparison of the variations. The period image can shrink in dimension. There is no assertion about equality of integral monodromy groups, disconnected components or profinite characters. For the classical Lefschetz theorem and its fundamental-group conclusion for general sections, see [Kollár](https://arxiv.org/abs/1403.2670).

### Principal opens

On $S=\{p\ne0\}\subset\mathbb C^d$, [`FlagJets.uniform_arc`](../ZilberPink/FlagJets/Generic.lean) gives a single exponent pattern. Let $b$ bound the total degree of $p$. The integer $N>0$ depends only on $R$ and $b$. Delete the zeros of $p(x+\gamma(t))$ from the parameter line, mark $0$, and use the [regular map](../ZilberPink/FlagJets/Principal.lean) $t\mapsto x+\gamma(t)$, where

$$
\gamma_i(t)=t^{(N+2)^d+(N+2)^i},\qquad 0\le i<d.
$$

The exponent pattern works at every point, for every weight and ordering of Hodge labels. The proof gives no effective bound for $N$. The formula for the exponents can give very large degrees.

1. Normalize the period flag in the flat marking at $x$ by choosing a basis of its central flag and writing nearby flags in the unique lowering coordinates. Every straight line through $x$ meets at most $b$ punctures. On each such line the [bounded rational differential equation](FRAMES.md#uniform-numerator-degrees-and-arithmetic-conjugation) has free coefficients and an invertible initial value. The derivatives of the lowering coordinates are rational expressions in this finite list of data. [Noetherianity](../ZilberPink/FlagJets/Rational.lean) applied to pairs of equations makes finitely many orders sufficient. There are only finitely many label orderings at bounded rank.
2. Each monomial of total degree at most $N$ has a different exponent on $\gamma$. Higher terms start at order $(N+1)(N+2)^d$. [The recovery formula](../ZilberPink/FlagJets/Encode.lean) uses only the derivatives below that order. [Field comparisons](../ZilberPink/FlagJets/Preservation.lean) apply a field map to individual derivatives. They require no continuity of that map.
3. Take an invertible operator preserving the central flag and compare two central frames related by that operator. The operator preserves the flag germ exactly when the normalized coordinates have the same derivatives on the arc through order $(N+1)(N+2)^d-1$. A scalar shift gives the test for singular operators too. Apply this test in the endomorphism system to a [rational Lie projector](../ZilberPink/FlagJets/Generic.lean). Near the center, preservation of the filtration by the projector detects membership of the grading in the projected Lie space. This tests the entire marked generic group.
4. Adjoin a constant copy of $V_x$. In the generic Lie algebra of this pair, take the operators vanishing on the constant copy. On the moving copy the [span of their commutators](../ZilberPink/FlagJets/Monodromy.lean) is exactly the algebraic monodromy Lie algebra. It suffices to choose the order in step 1 for rank up to $(2R)^2$.

### General bases

Here the order can depend on the base and the center. In smooth local coordinates the entries testing whether a constant matrix preserves the flag are analytic and linear in the matrix. [Their spaces of vanishing jets stabilize](../ZilberPink/FlagJets/Pointed.lean) by finite dimension. [Deligne’s finiteness theorem](https://publications.ias.edu/node/402), in the [version for underlying local systems up to rational isomorphism](../ZilberPink/AACDeligne.lean), permits a common order for representatives of the rational local systems. A transport isomorphism need not preserve the filtration. The proof transfers equality of monodromy Lie algebras first, then recovers the marked generic groups by the fixed-part theorem. [The graph of the local arc](../ZilberPink/FlagJets/Graph.lean) yields the pointed algebraic curve. Retaining the parameter as a coordinate avoids a smoothness assumption on its image.

## What the jets say about descent

For a principal open, suppose the single arc has algebraic punctures and admits a realization with arithmetic connection matrix and coordinate filtration in the **same** frame. [`FlagJets.algebraic_ray_jets`](../ZilberPink/FlagJets/Arithmetic.lean) produces one central basis in which, on every algebraic direction, all derivatives of the normalized flag coordinates are algebraic. [`taylor_of_rays`](../ZilberPink/FlagJets/Preservation.lean) recovers the coefficients of each homogeneous Taylor term from these derivatives.

- In rank at most three, with algebraic $p$ and $x$, [`algebraic_jets_of_rank_le_three`](../ZilberPink/FlagJets/Arithmetic.lean) needs no realization hypothesis in any pure weight.
- In arbitrary rank, suppose the monodromy Lie algebra equals the **full** generic Mumford–Tate Lie algebra and the punctures are algebraic. [`algebraic_jets_of_full`](../ZilberPink/FlagJets/Arithmetic.lean) uses [an arithmetic realization of the **unfiltered** connection](../ZilberPink/HiggsScalarFiltered.lean) on the one curve, with logarithmic frames at its punctures and infinity. When the monodromy Lie dimension is at most five, the theorem dispenses with this realization hypothesis and retains full Lie equality and algebraic punctures. In positive lattice rank, [full Lie equality](../ZilberPink/ABATorus.lean) forces weight zero because monodromy preserves the polarization while the weight torus acts by scalars.

## Comparing the jets at different points

Write $A=\{p\ne0\}\subset\mathbb C^d$ and let $\sigma$ be an automorphism of $\mathbb C$ fixing $\overline{\mathbb Q}$ pointwise. The coordinates of the normalized flag are analytic in the displacement from a center. In a comparison, an invertible matrix $E$ works for **every** adapted basis $B$ at the first center. The basis at the second is $E\,\sigma(B)$. Derivatives along $\sigma(v)$ there are $\sigma$ of the derivatives along $v$ at the first center.

- [`move_of_arc`](../ZilberPink/Recenter/Transfer.lean) transports a comparison from one pair of centers to another. The displacements must correspond under $\sigma$. The two systems can live on different complex principal opens, with the same ordered Hodge labels. One finite sample on the encoding arc at the initial centers suffices if its order satisfies `Determines`. A flat bilinear operation intertwined at the initial centers is intertwined at the new centers too. Here flatness means every path transport preserves the specified operation in the native markings.
- [`comparesWith_iff_sample`](../ZilberPink/Recenter/Samples.lean) characterizes comparison for all $\sigma$ and all pairs $x,\sigma x\in A$. At any one algebraic center there must be an adapted basis in which **both** the finite sample and the structure constants of the operation are algebraic. Specialization takes place in the constructible set of attainable coefficient lists. The basis itself may be transcendental.
- [`moving_arc_criterion`](../ZilberPink/Recenter/Curves.lean) applies this to the moving adjoint and its Lie bracket. Take an algebraic center and assume the punctures of the selected arc are algebraic, as holds when $p$ has algebraic coefficients. An arithmetic realization of the **unfiltered** logarithmic connection on the arc implies comparison on $A$. If the [flat ideal](../ZilberPink/GaugeRigidityFactor.lean) is zero, the implication reverses. This last hypothesis excludes a complex simple ideal wholly of type $(0,0)$.

The order $N$ in the moving criterion depends only on bounds for the original rank and $\deg p$. The jet cutoff $(N+1)(N+2)^d-1$ still depends on $d$. The proof gives no effective value of $N$. With zero flat ideal, [`connection_of_comparison`](../ZilberPink/Recenter/Curves.lean) gives the same converse for any regular map from an algebraically punctured line that preserves the marked generic group and the algebraic monodromy Lie algebra of the based system. It requires an algebraic mark and algebraic images of algebraic parameters.

The argument uses the [uniform curve](../ZilberPink/FlagJets/Generic.lean), [filtered descent on the line](../ZilberPink/HiggsScalarFiltered.lean) and [a rigidity criterion there](../ZilberPink/DiskGaugeArithmetic.lean). It transports Taylor data using filtered differential equations on lines. It never applies $\sigma$ to an analytic limit. The comparing matrices can vary with the automorphism and the pair of centers. There is no lattice or cocycle assertion. In any pure weight through rank three, [`compares_small`](../ZilberPink/Recenter/Transfer.lean) proves flag comparison for $p$ over the algebraic numbers. See the [projector application](FIELD.md#projectors-at-arbitrary-centers) for a class where more can be proved.

## Local filtered Lie connections

Fix an integral variation on $A=\{p\ne 0\}\subset\mathbb C^d$. Take the moving adjoint of a monodromy splitting and its Lie bracket. The polynomial $p$ can have complex coefficients. The [local descent theorem](../ZilberPink/Recenter/Descent.lean) proves equivalence of the following conditions.

1. At one chosen point, in local coordinates for the **whole base**, the moving adjoint admits an analytic frame in which the connection, the Hodge filtration and the Lie bracket have coefficients regular over $\overline{\mathbb Q}$ as germs. The center can be transcendental.
2. For each $\sigma\in\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$ and $x,\sigma x\in A$, one semilinear comparison identifies the normalized filtration jets and the bracket.
3. At any one algebraic center, in a single adapted basis, the structure constants and a finite sample of the normalized filtration jets are algebraic. The sample order must satisfy the determination theorem above.
4. There is a **classical open cover** with one such frame at each center. Every change of frame is regular over $\overline{\mathbb Q}$ as a germ at each point of the overlap. The changes satisfy the identity and cocycle laws.

Here regularity of a scalar germ means equality nearby to a ratio of polynomials over $\overline{\mathbb Q}$ in affine coordinates, with denominator nonzero at the point. The frames in the flat lattice coordinates can be transcendental. The cocycle in condition 4 concerns changes of frame. Condition 2 does not impose a Galois cocycle on the comparing matrices.

### Why the changes of frame are arithmetic

The [determinant lines](../ZilberPink/Recenter/Determinants.lean) of the Hodge steps span monodromy-invariant spaces as the point varies. On those spans, [normalized projective frames](../ZilberPink/Recenter/JetFrames.lean) give linear measurements of the infinitesimal action, independent of the scalar used to represent a line. Their common kernel is contained in the ideal that preserves the flag germ, of type $(0,0)$. [Projection along its Killing complement](../ZilberPink/Recenter/Invisible.lean) supplies the missing coordinates. This projector is fixed by arithmetic automorphisms and commutes with path transport.

Choose one comparison per point and automorphism fixing that point. On the invisible ideal replace the linear part by the identity. A nonsingular minor of the measurements gives a [local frame](../ZilberPink/Recenter/Adapted.lean). On overlaps the two corrected comparisons represent the same matrix in different flat markings. They cancel in the change of frame, which is therefore fixed at every nearby point by every automorphism fixing that point's coordinates. Analyticity then gives regularity over $\overline{\mathbb Q}$. For the reverse implication, work near an algebraic point of the original patch and use its differential equations for the comparison of Taylor coefficients.

### When the atlas exists

**moving_atlas_of_arc** suffices if the unfiltered moving connection on the selected arc has an arithmetic logarithmic realization and the center and punctures are algebraic. See the separate [rank test on that arc](MONODROMY.md#rank-bounds-and-arithmetic-rigidity).

If $p$ has algebraic coefficients, **moving_atlas_of_small_ideals** requires neither a connection hypothesis nor a comparison hypothesis in either of two cases. The monodromy Lie algebra has dimension at most five, or each complex simple ideal is rational and has dimension three. Monodromy may permute those ideals.

## From one germ to a finite Zariski cover

Keep $A$, the moving adjoint $U$ and the Lie bracket as above. Require that **no nonzero complex ideal of the moving Lie algebra preserve the whole filtration germ**. Equivalently, no simple complex ideal at the reference point lies entirely in the Hodge summand of type $(0,0)$ (in Lean, `D.flatIdeal = ⊥`). Individual vectors of that type are allowed. It holds if each simple complex ideal is rational, and in particular in both monodromy cases above.

[**Descent.zariski_iff_patch**](../ZilberPink/FilteredLie/Gluing.lean) then identifies a fifth equivalent condition. Finitely many principal affine opens, cut out by nonvanishing of polynomials over $\overline{\mathbb Q}$, cover $A$. On each use a flag frame, Lie structure constants and connection matrices $K_i$ given by rational functions over $\overline{\mathbb Q}$ regular on that open. The transition from chart $C$ to chart $B$ is one invertible matrix $X$ of rational functions regular on the whole overlap. It intertwines the flags and brackets, and
$$
\partial_i X=X K_{C,i}-K_{B,i}X.
$$
The transitions satisfy the identity and cocycle laws. An analytic change of basis in each flat marking realizes these data in $U$ with equation $\partial_i F=F K_i$. For complex $p$, the arithmetic charts can extend beyond $A$. The realization is asserted only on $A$.

**zariski_of_small_ideals** proves this condition outright in both cases above when $p$ has algebraic coefficients. By **ternary_sum** and **zariski_of_rank_two_sum**, this includes arbitrary finite sums of variations of the same weight if each summand has monodromy Lie dimension at most five, in particular if each has rank at most two. There is no independence assumption. In **exists_six_dimensional_presentation** the two Legendre systems at $t$ and $t+1$ give a rank-four example with joint monodromy Lie dimension six on $\mathbb C\setminus\{-1,0,1\}$.

**zariski_iff_arc** is the general test with zero flat ideal. If the center and punctures are algebraic, the condition is equivalent to requiring that the moving adjoint on the selected arc admit an arithmetic unfiltered logarithmic connection. **zariski_arc_traces** replaces that test by the following condition on any one complex logarithmic realization of the arc. For each equation conjugated by $\sigma\in\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$, the trace of parallel transport along every ordinary loop at every base point belongs to $\mathbb Z$. Such a complex realization always exists. No general proof of trace integrality, or identification of these ordinary loops with étale Galois substitutions, is given.

### Proof of compatibility

1. Express the flag, bracket and connection of a local frame in [absolute affine coordinates](../ZilberPink/FilteredLie/Charts.lean). A germ of an overlap gives a rational change satisfying the horizontal equations, flag and bracket identities away from a proper arithmetic hypersurface. The changes compose and invert there. Connectedness gives a change between every two charts.
2. [Remove poles](../ZilberPink/FilteredLie/Transitions.lean) for a change and its inverse. Write all entries as $c_i/q$, with no common nonunit divisor of $q$ and every $c_i$. If $h$ clears the connection denominators, then $q\mid h c_i\,\partial_j q$ for every $i,j$. In characteristic zero each irreducible divisor of $q$ divides $h$. Thus specialization is invertible everywhere the two charts are defined.
3. In the flat marking of one chart, a [horizontal automorphism](../ZilberPink/FilteredLie/Gauges.lean) is constant locally. For this constant automorphism $T$, preservation of the bracket and filtration gives $v-Tv$ in the flat ideal for every vector $v$. Hence $T$ is the identity (**moving_gauge_identity**). This proves uniqueness over the function field, hence the cocycle law for all triples. The original analytic frames give the realization, and Zariski quasi-compactness gives a finite cover.

### Comparison on fibers

In [**ZariskiPresentation**](../ZilberPink/FilteredLie/Presentation.lean), Lean verifies zero curvature on the base. All chart and transition formulas have coefficients in a single number field $K$ (**exists_field**). If $p$ has algebraic coefficients, enlarge $K$ to include them so that $\operatorname{Aut}(\mathbb C/K)$ preserves $A$ (**exists_field_base**). For arbitrary $p$, take $\sigma\in\operatorname{Aut}(\mathbb C/K)$ and require $x,\sigma x\in A$. Any chart $i$ containing $x$ also contains $\sigma x$. Its change-of-basis matrices in the native flat markings give
$$
E_{\sigma,x}=F_i(\sigma x)\,\sigma(F_i(x))^{-1}.
$$
This matrix is independent of the chart. It compares the brackets, the flags and all normalized directional jets in every adapted basis (**transport_jets**). In particular this allows comparison at distinct algebraic conjugates over $K$. For three points in the base,
$$
E_{\tau\sigma,x}=E_{\tau,\sigma x}\,\tau(E_{\sigma,x}).
$$
The proof compares the recurrences for Taylor coefficients. No automorphism is applied to an analytic limit. The matrices depend on the chosen presentation. There is no assertion of rationality or integrality in the Betti markings. The proof supplies no bound on a rational projector denominator.

### Regular singularity along meromorphic arcs

[**ZariskiPresentation.log_boundary**](../ZilberPink/FilteredLie/Boundary.lean) applies to **every** presentation of the moving adjoint with zero flat ideal. Let $g(t)$ have coordinates meromorphic at zero and take values in $A$ for all sufficiently small $t\ne0$. Some chart contains this punctured germ. In every such chart the pulled-back horizontal equation has coefficient
$$
B(t)=-\sum_i g_i'(t)K_i(g(t)).
$$
There is a matrix $C$ meromorphic at zero, invertible away from zero near the origin, with meromorphic inverse and
$$
C'=TC-CB,\qquad |t|\,\|T(t)\|\le M.
$$
This is [**LogFrameAt**](../ZilberPink/ACXLogFrame.lean). The arc may tend to a deleted point or have poles. Neither algebraicity of the arc nor any hypothesis on its monodromy is required.

1. On a rational parameter line where the filtered Lie automorphism germ is trivial at one mark, compare a chart to an adapted [logarithmic frame](../ZilberPink/FilteredLie/LogFrames.lean). At each ordinary point, automorphisms fixing the point and one countable field of coefficients fix the Taylor recurrences in both normalized frames. Rigidity forces them to fix the actual comparison. Analyticity gives rational functions over $\mathbb C$ for this change of basis and its inverse.
2. Approximate the given arc at zero by such a rational curve. At $t=1$ interpolate a finite jet determining the filtration germ on the base, so the zero flat ideal gives the required rigidity. At zero, match the original Laurent expansion to arbitrarily high order. This ensures arbitrarily high contact of the two pulled-back coefficients after multiplication by $t$.
3. Write $A_0(t)$ for the coefficient of the approximating equation and $r$ for the **rank of the moving adjoint**. Choose the precision so that $tA_0$ and $tB$ have pole order at most $m$ and $t(B-A_0)$ vanishes to order at least $rm$. [**Saturation.perturbation**](../ZilberPink/FilteredLie/Saturation.lean) transfers regular singularity from $A_0$ to $B$.

The third step uses the classical saturation argument of [Gérard and Levelt (1973), Theorem 4.2](https://www.numdam.org/article/AIF_1973__23_1_157_0.pdf). Lean chooses a frame of minimal determinant order among columns obtained by iterating $t(\partial_t-A_0)$ on the standard basis. A logarithmic frame ensures a common lower bound on their orders. Cramer's rule makes the coordinates of all iterates holomorphic in the selected frame. At zero they satisfy a matrix recurrence. Cayley–Hamilton shows that the first $r+1$ iterates, including the initial columns, already span there. Thus the frame has pole order at most $rm$ and its inverse is holomorphic. The same frame makes the perturbation logarithmic. The cutoffs in this proof need not be optimal.

This result does not construct compatible boundary lattices on a compactification or extend the filtration there. The changes of frame in the theorem need not have algebraic coefficients.

### What is needed in the Betti marking

For the moving adjoint with individually rational three-dimensional monodromy ideals, [Lean proves the rationality test](TERNARY.md#how-the-fields-are-obtained) on principal affine opens. The denominator bound in the integral marking remains open in general.

Let $R_x$ be the complexified Lie algebra of the point Mumford–Tate group of $U$. Write $E=E_{\sigma,x}$ and $y=\sigma x$. Since $R_x$ is rational, its semilinear image is $S=ER_xE^{-1}$. Let $P_x$ be the rational orthogonal projector onto $R_x$ in the endomorphism space. The transported projector is
$$
P'=\operatorname{Ad}(E)\,P_x\,\operatorname{Ad}(E)^{-1}.
$$

[**GradingProjector.carried_rational_iff**](../ZilberPink/FilteredLie/Projectors.lean) proves that **$S$ is rational if and only if some nonzero integer clears $P'$**. In that case $S$ contains the actual grading at $y$, its filtered rank equals that of $R_x$, and $P'$ is the orthogonal projector onto $S$ for the target polarization. The orbit dimension at $y$ is at most that at $x$. A clearing integer supplies a [certificate](../ZilberPink/GradingProjectorCert.lean) with this rank bound. The theorem does not identify $S$ with $R_y$.

There are two issues in this comparison. First, $\sigma$ need not commute with complex conjugation. The transported grading agrees with the target grading on the associated graded of the filtration. Their difference raises the filtration. The dimensions of the filtration steps on $S$ equal those on $R_x$. If $S$ is stable under complex conjugation, this symmetry forces the positive-weight projection to preserve $S$. Subtracting the positive part recovers the actual grading. Second, the argument does not assume that $E$ preserves the polarization. Point Lie projectors are self-adjoint for the trace form, and the transported algebra acts by inner derivations skew for the target polarization. These two facts give self-adjointness of $P'$ for that polarization.

[**Arithmetic consequences**](../ZilberPink/FilteredLie/Arithmetic.lean) distinguish two automorphism groups.

* For an algebraic principal open, suppose $S$ is rational whenever the source orbit dimension drops and $\sigma$ fixes all algebraic numbers. Orbit dimension is then invariant everywhere. All special subvarieties of the presented variation and all relative optima on arithmetic closed inputs are defined over $\overline{\mathbb Q}$. On a smooth model stable over $\overline{\mathbb Q}$, descent of all special subvarieties is equivalent to the one-sided orbit-dimension test at strict drops. Rationality of the transported Lie spaces is a sufficient condition.
* For a smooth base of dimension at most one, fix a number field $K$ and a tuple of complex functions $f$. Test only points $x$ where orbit dimension drops by at least two. Require that for each $\sigma\in\operatorname{Aut}(\mathbb C/K)$ there be a point $y$ with $f(y)=\sigma f(x)$ and a semilinear filtration comparison carrying $R_x$ to a rational space. **RationalLossWitnesses** is this hypothesis. For a regular pullback of the presented variation one can take $f$ to give the affine coordinates of its image, provided the required conjugates occur there, $K$ contains the coefficients and the Lie spaces pass the rationality test.

In the second case all coordinates of $f(x)$ are algebraic, by countability of strict drops on a curve. Put $d_x=[\mathbb Q(f(x)):\mathbb Q]$. There are at least $d_x/[K:\mathbb Q]$ distinct conjugate tuples of the same degree. Applying the [subpower count](COUNTING.md#many-conjugates-with-small-certificates) to one point per tuple proves that finiteness of relative optima on every closed input is **equivalent** to a bound $a d_x^k$ for the least certificate denominator at every tested point, with $a,k$ fixed. The certificate can be chosen independently at each point. The bound gives both atypicality conclusions at any domain level containing monodromy where the period map is proper. The rationality test and polynomial bound are open in general.

**Limits.** This is a coordinate presentation of the complex moving adjoint. With zero flat ideal, general existence of the initial arithmetic frame remains open. With a nonzero flat ideal, even passage from the analytic atlas to a finite Zariski presentation remains open. Regularity on arcs does not supply a dyadic realization. In particular the presentation alone does not supply the [arithmetic system used by the manuscript](../../REVIEW.md).

The uniform height and denominator estimates remain open. In the [manuscript](../../main.tex) the [scalar test of Lemma 5.4](DESCENT.md) applies to generated flags. The present comparisons do not establish it, the general descent of an unfiltered connection, simultaneous comparison for arbitrary diagrams in Lemma 5.5, or the passage to complex parameters in §6.
