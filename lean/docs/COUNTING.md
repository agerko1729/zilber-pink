# Counting points on a period curve

[Proofs by topic](README.md) · [Exact statement and open problems](../THEOREM.md) · [Compact counts in higher-dimensional bases](PERIOD-GRAPHS.md#a-fixed-family-of-dimension-two)

Fix a polarizable integral pure variation $V$ on a smooth irreducible complex quasi-projective model curve $S$. Write $a(Y)$ for the generic Hodge orbit dimension on $Y$. The loss at $x$ is $a(S)-a(\{x\})$.

**On the entire curve**, for any $\varepsilon>0$ there is a constant $C(V,\varepsilon)$ such that the number of distinct points of loss at least two and height at most $H$ is at most $C(V,\varepsilon)H^\varepsilon$ for $H\ge1$. This is a subpower bound. It leaves open the possibility of infinitely many points whose heights grow sufficiently fast.

The [numerical count](../ZilberPink/BoundaryCount/Conclusion.lean) has three forms.

| Theorem in `Variation` | Quantity bounded |
| --- | --- |
| `count_certificates` | Least clearing denominator among [rational grading projectors certifying loss at least two](../ZilberPink/GradingProjectorCert.lean) |
| `count_loss` | [Least denominator](../ZilberPink/RationalAdvanceMax.lean) of the projector onto the **full** point Lie algebra |
| `count_intrinsic` | [Intrinsic tensor height](../ZilberPink/AATHeight.lean) of the point |

The first theorem takes a positive integer cutoff. Different points can use different projectors. A point with several certificates is counted once. None of the three heights is a Weil height of the base point. These estimates require no arithmetic model, period level, properness, simplicity of the adjoint group or absence of fixed factors.

[Finitely many transverse curves extend the count to divisors](SECTIONS.md#counting-divisors) by full projector denominator or tensor height on bases of arbitrary dimension.

## The singularity clause

At a domain level containing monodromy, suppose the period map is proper. [`BKU.count_atypical_denominator` and `BKU.count_atypical_intrinsic`](../ZilberPink/BoundaryCount/Images.lean) count **all** atypical special subvarieties at that level by the second and third heights. The constant may also depend on the level. Arithmetic levels need not be neat.

The dimension inequality on a curve gives precisely the singletons of loss at least two. Any other atypical subvariety maps entirely into the singular locus of the period image. The preimage of that locus is proper and Zariski closed in the curve, hence contains only finitely many subvarieties. Adding this fixed number to the numerical count preserves the estimate.

## Why the estimate needs loss two

1. [Marking](../ZilberPink/PointBounds/Height.lean) and [clearing denominators](../ZilberPink/PointBounds/Certificates.lean) give integer columns spanning the certifying space $R$. In a fixed neighborhood the absolute value of each entry is at most a constant times the denominator. The point grading lies in $R$.
2. Let $M$ be the Lie algebra of algebraic monodromy in that marking, $F$ the flag parabolic at the point and $m$ the orbit dimension contributed by $M$ at the center. The [fixed-part calculation](../ZilberPink/PointBounds/Monodromy.lean) puts the displacement of the grading in $M$. It bounds the rank of $R\cap M$ modulo $F$ by $m-2$. In particular there are no such points in the neighborhood if $m<2$.
3. Choose $m$ [algebraically independent functions of the period flag](../ZilberPink/PointBounds/PeriodCoordinates.lean). A polynomial identity on the period germ continues along loops. It must therefore hold on the monodromy orbit, where the coordinates have open image. Algebraic independence of these functions is compatible with the analytic dimension of the parameter disk being one.
4. In the [constructible incidence condition](../ZilberPink/PointBounds/Flags.lean), hold the witness columns and finitely many chart coefficients fixed. For every field derivation killing these scalars the derivative of the grading belongs to $R\cap M$. Its class modulo $F$ determines the derivative of the flag coordinates. Thus [at most $m-2$ independent directions remain](../ZilberPink/PointBounds/FlagRank.lean), even on the complex auxiliary locus.
5. [Field derivations](../ZilberPink/PointBounds/FieldDirections.lean) span every coordinate direction outside a meagre set. [Elimination with parameters](../ZilberPink/PointBounds/Incidence.lean) yields equations of uniformly bounded degree. The dimension bound saves two powers of the degree in the count of joint monomials. Taylor approximation consumes one.
6. At very small distances from a center, either one Taylor order dominates, giving an [integer minor of absolute value less than one](../ZilberPink/PointBounds/Taylor.lean), or two orders are comparable. In the latter case the distances to the center lie in a [controlled range of ratios](../ZilberPink/PointBounds/Disks.lean). [Iterating on sets of coordinates](../ZilberPink/PointBounds/Plots.lean) bounds the number of parameters by a fixed power of a scale $T$ even when the entries can be as large as $T^k$ for arbitrarily large $k$. A finite cover gives the estimate on each compact subset.

## Extending the estimate to the punctures

A finite cover by neighborhoods with bounded period coordinates would not suffice on a noncompact curve. The [global proof](../ZilberPink/BoundaryCount/Conclusion.lean) removes finitely many points, projects to a punctured line and treats the ends of the finite cover as punctured disks. The remainder lies in a compact set. Two bounds on each end are uniform all the way to the puncture.

1. **Size of the integer columns.** After a power substitution, use a flat marking on a logarithmic strip and write $N$ for the nilpotent monodromy logarithm. If an integral middle Hodge class $v$ has polarized pairing at most $K\ge1$, its norm in this marking is [polynomially bounded in $K$](../ZilberPink/BoundaryCount/Classes.lean). At depth greater than $CK$, one has $Nv=0$ and $\|v\|\le CK$. The proof uses the rational lattice gap and [opposed filtrations on weight quotients](../ZilberPink/BoundaryCount/Descent.lean). The [cleared projector](../ZilberPink/BoundaryCount/Witness.lean) is such a class in the endomorphisms of the endomorphism variation. Its pairing is at most $(rd)^2$ for lattice rank $r$ and clearing integer $d$. Thus its integer entries are polynomially bounded in $d$ even when the point is arbitrarily close to the puncture.
2. **Number of points.** Put $t=-\log z$ on a branch of bounded imaginary part. The [period coordinates](../ZilberPink/BoundaryCount/Coordinates.lean) are ratios of polynomials in $t$ with coefficients holomorphic in $e^{-t}$ near zero. After clearing a common denominator, [interpolation on the strip](../ZilberPink/BoundaryCount/Strip.lean) separates exponential orders and then polynomial powers. When one term dominates, the [error relative to its coefficient](../ZilberPink/BoundaryCount/Sampling.lean) is small enough to force integer minors to vanish. [Comparable terms](../ZilberPink/BoundaryCount/Disks.lean) are handled on disks. The resulting bound has no dependence on a maximum depth.

For background on Hodge classes near a degeneration see [Cattani, Deligne and Kaplan, Theorem 2.5](https://arxiv.org/pdf/alg-geom/9402009#page=6). Their theorem gives finiteness for fixed $K$ in several variables and membership in a limiting filtration. The Lean estimate above keeps track of $K$ in one variable. It does not assert membership in a limiting filtration.

## Related counting results

This use of subpower estimates belongs to the counting approach of [Pila and Wilkie, Theorems 1.8–1.10](https://www.math.ens.psl.eu/~zchatzid/papiers/o-min-21/Pila-WIlkie.pdf#page=6) and [Habegger and Pila, §7](https://arxiv.org/pdf/1409.0771#page=22). The Lean proof treats a specific analytic and algebraic incidence problem directly. It does not formalize their general o-minimal counting theorems. No claim of mathematical priority is intended.

[Urbanik, §1.3 and Theorem 1.10](https://arxiv.org/pdf/2512.04491#page=4) assumes that the generic adjoint group is $\mathbb Q$-simple. For fixed tensor order, his theorem gives a global subpower bound in the polarization norm parameter for the **sum of degrees** of the isolated maximal atypical special subvarieties of period dimension zero. His complexity and hypotheses differ from those of the curve count above. In particular, a comparison of these heights has not been formalized.

## Many conjugates with small certificates

Let $f:S\to\mathbb C$ be any function. Fix $\delta>0$, $A>0$ and $k\in\mathbb N$. For an irreducible polynomial $p$ over $\mathbb Q$ of degree $d$, suppose at least $\delta d$ distinct points $y\in S$ satisfy both conditions below.

* $f(y)$ is a root of $p$.
* A projector of denominator at most $Ad^k$ certifies loss at least two at $y$.

Then [`finite_certificate_packets_global`](../ZilberPink/PointBounds/Conjugates.lean) proves that the union of the roots of **all** such polynomials is finite. Distinctness is required of the points on $S$. Their images under $f$ can coincide. For the coordinate on a punctured line, a fixed positive fraction of the distinct conjugates suffices. There is no Weil height hypothesis.

Taking $\varepsilon=1/(2(k+1))$ gives $\delta d\le C\sqrt d$. This bounds $d$ and hence the certificate denominators. Only finitely many points on $S$ then qualify. Each algebraic image has finitely many conjugates. Producing enough witnesses with the stated properties is an additional problem for general $V$.

## Elliptic sums on curves

Work on any smooth complex model curve. For an algebraic point $x$ write $d(x)$ for the degree over $\mathbb Q$ of the field generated by its homogeneous coordinate ratios and $h(x)$ for the absolute logarithmic projective Weil height. Enlarging the field in which one writes the coordinates cannot increase $d(x)$.

For any fixed finite sum of integral elliptic variations, [`finite_elliptic_polynomial_height_complex`](../ZilberPink/ModularCurves/ComplexHeight.lean) proves that **only finitely many algebraic points in the numerical atypical locus satisfy**

$$
h(x)\le H\,d(x)^k
$$

for any fixed $H$ and $k\in\mathbb N$. The degree is unrestricted. Constant summands are allowed, including those with transcendental invariant.

The [complex case](../ZilberPink/ModularCurves/ComplexHeight.lean) chooses a coordinate of maximal algebraic degree among the nonconstant chart coordinates. A fixed factor accounts for the constant coordinates. The chosen coordinate can vary with the point. On each irreducible Legendre lift, it suffices to test selected triples and quadruples. For an arithmetic projection with all coordinates moving, a two-way comparison of scalar values transfers the polynomial height bound to the projected curve. Separate finiteness results cover projections with constant coordinates and projection closures that are not defined over $\overline{\mathbb Q}$. This argument does not descend the original model.

The earlier [proof on a stable model](../ZilberPink/PointBounds/Elliptic.lean) uses projection to a punctured line. Automorphisms fixing finitely many complex coefficients yield a positive fraction of the conjugates. The lifts preserve orbit rank. The [elliptic comparison](ELLIPTIC.md) and the [projector estimate](PROJECTOR-HEIGHT.md) give certificates of polynomially bounded denominator. On a stable model, `finite_represented_polynomial_height` transfers the result to a variation represented by the sum pointwise on a set nonmeagre in the analytic topology.

On a line with algebraic punctures, if **each summand has positive period dimension**, every loss-two parameter is algebraic. In this case `moving_elliptic_iff_polynomial_height` identifies [`ImageLocusConclusion`](../ZilberPink/ImageConclusion.lean) with the existence of one such polynomial bound for all loss-two parameters. The equivalent constant-height formulation is `moving_elliptic_iff_height`. The [independent proof on punctured lines](RATIONAL-CURVES.md#elliptic-variations-on-a-punctured-line) now establishes numerical finiteness **without** a height cutoff, even with fixed factors and arbitrary complex punctures.

## What remains open on a curve

[`finite_curve_certificates`](../ZilberPink/PointBounds/Curves.lean) gives global finiteness at a fixed cutoff even for loss one. The [curve criterion](../ZilberPink/CurveCriterion.lean) requires finiteness at loss two **without** a cutoff. A single pair certificate of loss one, as used in the [general estimate](FACTORS.md), cannot be substituted for a loss-two certificate in the subpower count. [Loss-one points can be Zariski dense](../ZilberPink/BKUBorderline.lean).

[`finiteOptima_of_samples`](../ZilberPink/PointBounds/Conjugates.lean) expresses the missing input without choosing a field. Write $c(x)$ for the least certificate denominator at loss two. Suppose that for every such $x$ there is a finite set $E$ of loss-two points **containing $x$**, with $c(y)\le A|E|^k$ for every $y\in E$ and fixed $A,k$. The count bounds $|E|$ and hence $c(x)$. Conversely, given a uniform bound, take $E=\{x\}$. Thus existence of the samples under these quantifiers is itself equivalent to uniform boundedness on this curve. It gives no independent evidence for that bound.

## A smaller test for the open projector bound

An [example with four distinct split factors](RATIONAL-CURVES.md#a-nonempty-four-factor-test) realizes the maximal list size at $d=1$. It has loss two and satisfies the uniform bound.

The original [estimate on lists](FACTORS.md) tests lists of length at most $2(d+1)$ on a principal open of complex affine $d$-space with $d>0$. The [matching criterion](../ZilberPink/PointBounds/Pairs.lean) retains two further restrictions without changing the conjecture.

* At length $2(d+1)$ it suffices to test points where the list splits into $d+1$ disjoint pairs. On **every** subset the loss relative to its generic rank on that base must equal the number of pairs entirely contained in it. In particular every singleton has loss zero.
* If the length is $n$ and $g$ members have both generic orbit dimension at least two and monodromy Lie algebra with no nonzero proper rational ideal, it suffices to test $n\le 2\lceil(d+1)/2\rceil$ or $n+g\le 2(d+1)$. For example, on a curve, if all members meet these two conditions, lists of length at most two suffice.

These restrictions apply to a selected sublist that still has loss greater than $d$. They need not hold on the original list. The proof uses the [combinatorics of rank loss](../ZilberPink/PointBounds/Loss.lean), the jump in the rank for a simple factor and finiteness of the choices of sublist. [`PairProjector.conjecture_iff_matching`](../ZilberPink/PointBounds/Pairs.lean) is an **equivalence**. The bound required by `MatchingEstimate` is still open.

## What remains on a punctured line

Fix a polarizable integral pure variation of any rank on $\mathbb C\setminus P$, for any finite $P$. Impose the level and properness hypotheses of [`BKU.Conjecture`](../ZilberPink/BKUStatement.lean). [`BKU.neat_line_iff_short`](../ZilberPink/RationalCurves/ShortLists.lean) constructs one finite list of weight-zero systems. At this level, **finiteness of maximal atypical subvarieties is equivalent to finiteness of the following point sets**, indexed by subsets of the list. The atypicality test includes the singular-image clause. The point sets test numerical loss only. The equivalence concerns finiteness, without identifying these loci pointwise. There is no rationality or dimension hypothesis on the original Lie ideals.

Write $f_x(H)$ for the generic orbit dimension of the sum indexed by $H$ minus its orbit dimension at $x$. Call a member *large* if it moves and has generic orbit dimension at least two. For each subset $H$ of size at most three containing a large member, the set `PairProjector.shortLoss H` tests points $x$ as follows.

- Require $f_x(H)\ge 2$ and $f_x(T)<2$ on every proper subset $T$.
- For three members, require exactly one large member $U$. Its singleton has loss one. The other two singletons have loss zero, their pair has loss one, and the triple has loss two.

These conditions are simultaneous at the **same point**. No finiteness of the loss-one loci separately is required. The test includes a possible stationary member. **Finiteness of the residual sets is unproved in general**, even on this base.

### Why three suffice here

1. [Meridian monodromy](../ZilberPink/RationalCurves/Neat.lean) gives unipotent generators. The nilpotent logarithms of the generators lie in the monodromy Lie algebra. Each rational Lie ideal is therefore invariant under conjugation by the generators. Recursive decomposition gives moving systems with full monodromy Lie algebra and no proper nonzero **rational** ideal, plus one stationary system. The list preserves orbit dimensions on every closed irreducible input. It is independent of $x$.
2. The [rank jump for rationally simple systems](../ZilberPink/PointBounds/Pairs.lean) and subadditivity of the additional loss from inserting one specified member constrain any minimal subset witnessing loss at least two. Its size is at most four. If it contains a large member, at most three suffice, with the triple pattern above.
3. If there is no large member, [the theorem for one-dimensional moving domains](RATIONAL-CURVES.md#sums-with-one-dimensional-moving-domains) gives finiteness for the sublist of **all** such members. The remaining points belong to the union of the residual sets. Conversely, loss on a subset never exceeds loss on the whole list.
4. On a smooth curve with a proper period map at an arithmetic level, [finiteness of maximal atypical subvarieties is equivalent to finiteness of optima](../ZilberPink/RationalCurves/Line.lean). This last step needs no neatness. Before applying it, `PairProjector.line_iff_short` works without properness if monodromy is neat or generated by unipotents.

The four-factor example above is compatible with this reduction. Four slots can be necessary to **witness** a drop of two even when a theorem already gives finiteness for the entire list. The [general complex estimate](FACTORS.md) also includes lists with no neatness or unipotent generation assumption and bases of higher dimension.
