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

The uniform height and denominator estimates remain open. In the [manuscript](../../main.tex) the [scalar test of Lemma 5.4](DESCENT.md) applies to generated flags. The present comparisons do not establish it, the general descent of an unfiltered connection, simultaneous comparison for arbitrary diagrams in Lemma 5.5, or the passage to complex parameters in §6.
