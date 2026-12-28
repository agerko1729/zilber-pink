# Projector denominators and curves in powers of the modular line

The [isolated point estimate](ISOLATION.md) asks for a bound uniform in exceptional points. Here the arithmetic estimate grows with the cost of equations. Separate arguments give finiteness without a cutoff for certain systems with moving orbit dimension at most two and for [reciprocal projections](#reciprocal-projections-in-three-coordinates) of modular triples. See [prior work](RATIONAL-CURVES.md#prior-work) for results in the literature with wider scope.

**Curve criteria** · [One boundary point](#one-boundary-point-of-a-curve-in-a-legendre-product) · [Two poles in a triple](#two-poles-with-unrestricted-third-coordinate) · [A common cusp in any power](#a-common-cusp-in-any-modular-power)

## A denominator bound on arithmetic subvarieties

Let $S$ be a smooth coordinate model stable over $\overline{\mathbb Q}$. Suppose a weight-zero variation $U$ admits at each point a rational decomposition as in [**SplitFiber**](../ZilberPink/MatchSpinFiber.lean). The summands have dimension three, one Hodge line at each index $-1,0,1$, and a polarization with a nonzero rational isotropic vector. The splittings need not fit together over the base.

There is an integer $N$ such that for every closed irreducible $Y\subseteq S$ defined over $\overline{\mathbb Q}$,

$$
D_U(Y)\le (2+\mathrm{chartCost}(Y))^N.
$$

Here [$D_U(Y)$](../ZilberPink/RationalAdvancePath.lean) is the least positive integer clearing the denominator of the Lie projector of the generic Mumford–Tate group on $Y$. The [cost](../ZilberPink/ZLCost.lean) is the least [budget for equations](../ZilberPink/HeightTests.lean) in a chart that cut out $Y$ as a component. It bounds polynomial degrees, coefficient field degrees and logarithmic coefficient heights. This budget depends on $Y$ and the base model alone.

[**split_denominator** and **split_height_powers**](../ZilberPink/TernaryHeight/Bounds.lean) also give a bound on each fixed power of $S$, with a possibly different exponent. For the moving adjoint of a variation $V$, it suffices that the simple ideals of the complex monodromy Lie algebra are [rational and three-dimensional](../ZilberPink/SpinDimensionIdeals.lean) and each contains a [nonzero rational null vector](../ZilberPink/MatchSpinIdeal.lean) for the polarization of the moving adjoint. Monodromy may permute them. To transfer the bound on all powers to $V$ itself, **full_split_height_powers** assumes [**FullMonodromyLie**](../ZilberPink/MOFull.lean), equality of the algebraic monodromy and generic Mumford–Tate Lie algebras.

### Why pointwise comparison suffices

1. [Match the fibers](../ZilberPink/TernaryHeight/Legendre.lean) with a power of a Legendre adjoint. If a rational identification and its inverse have denominators dividing $b$, [conjugation](../ZilberPink/TernaryHeight/Projector.lean) costs at most a factor $b^4$ for the Lie projector.
2. On an arithmetic input choose a [dominant correspondence](../ZilberPink/TernaryHeight/Correspondence.lean) using a very general point. [Replace constant coordinates by constant variations](../ZilberPink/TernaryHeight/Criterion.lean) before passing to the arithmetic envelope. Otherwise a transcendental constant could become a moving coordinate there. The generic orbit dimension of the sum of the original and the modified comparison variation stays unchanged on enlargement, and rational matches propagate with a common clearing integer.
3. [Lift arithmetic subvarieties](../ZilberPink/TernaryHeight/ChartCost.lean) meeting the dense open in the projection. Their cost upstairs is bounded by the maximum of the original cost and a fixed budget. Apply the [elliptic height estimate](ELLIPTIC.md) upstairs. Noetherian induction on the exceptional closed sets gives one exponent for all inputs downstairs.

### Starting with one generic fiber

[**split_of_generic** and **generic_split_height_powers**](../ZilberPink/TernaryHeight/Generic.lean) sharpen the hypothesis. It suffices to have the splitting at **one** point attaining the generic orbit dimension. This uses propagation of a rational Hodge identification with a power of the Legendre adjoint.

More generally, let $V$ on $A$ and $W$ on $B$ have the same weight and rank. Both bases are smooth and stable over $\overline{\mathbb Q}$. Suppose monodromy accounts for the entire generic orbit dimension of $V$, and $p_W(B)=a_W(B)$, where $p$ denotes period dimension and $a$ Hodge orbit dimension. Suppose one fiber of $V$ attaining $a_V(A)$ is rationally Hodge isomorphic to a fiber of $W$. The latter fiber may be special.

[**generic_correspondence**](../ZilberPink/TernaryHeight/Generic.lean) gives a closed relation defined over $\overline{\mathbb Q}$ in $A\times B$, surjective over $A$. One integer clears a chosen rational identification and its inverse at every related pair. The relation need not pass through the original pair. No global isomorphism of local systems, finite projection or bound on numerators is asserted.

### Complex inputs and arithmetic witnesses

Write $E(Y)$ for the smallest closed subvariety defined over $\overline{\mathbb Q}$ containing $Y$. Under the ternary and isotropy hypotheses on the moving ideals, the [descent theorem](../ZilberPink/TernaryHeight/Envelopes.lean) assumes that monodromy supplies the entire generic orbit dimension. It shows that every special subvariety on every fixed power is defined over $\overline{\mathbb Q}$. For descent, each system in a list can also use monodromy invariance of all its rational ternary ideals in place of isotropy.

With isotropy and **FullMonodromyLie**, the bound on the original system extends to **every complex input** on each fixed power, with $\mathrm{chartCost}(E(Y))$ on the right. The exponent can depend on the power. Lie algebra equality is restrictive. In positive rank it forces weight zero because the monodromy preserves the polarization whereas the weight torus contributes scalars in nonzero weight. The moving adjoint has this equality.

For a sum with arithmetic special subvarieties, [**bound_iff_arithmetic_witnesses**](../ZilberPink/TernaryHeight/Envelopes.lean) characterizes the [pair bound](ISOLATION.md) on a set of points of $Y$. At each point $x$ one must find an arithmetic subvariety $Z$ such that

$$
x\in Z\subseteq E(Y),\qquad a(Z)<a(E(Y)),\qquad \mathrm{chartCost}(Z)\le b.
$$

One $b$ must work for the set. When the sum has weight zero, monodromy supplies its whole orbit dimension and one generic fiber splits, **split_polynomial_witness** gives the pair bound $(2+b)^N$. The subvariety can be much larger than the point. No uniform $b$ is known here in general.

## Moving orbit dimension at most two

[**MovingTwo.of_monodromy_rank**](../ZilberPink/TernaryHeight/MovingTwo.lean) gives finiteness of the optimal subvarieties on every closed input of a smooth complex base. It assumes a pointwise orbit comparison of the moving adjoint with powers of the Legendre adjoint and moving orbit dimension $m\le 2$. [Comparison](../ZilberPink/PointRealizationPair.lean) means that adjoining the moving fiber to the selected Legendre adjoint fibers leaves their joint orbit dimension unchanged. The fixed contribution to the original system is unrestricted. The proof uses the earlier two-moving-coordinate theorem and [comparison with a frozen fiber](../ZilberPink/FrozenOneOptima.lean). On curves at most two comparison coordinates need to vary. In higher dimensions an isolated excessive point would have to lose more than two orbit dimensions.

In particular, suppose the moving simple ideals are rational and ternary with a nonzero rational null vector in each, and the monodromy Lie algebra has dimension at most six. In this case its dimension is $3m$. At an [arithmetic level](../ZilberPink/ArithmeticFiniteness.lean) containing monodromy with proper period map, **BKU.ternary_moving_two** gives finitely many maximal atypical subvarieties and a proper union, with both the numerical and singularity tests. There is no height cutoff or arithmetic restriction on the base. A bound of two on period dimension alone does not give this result.

The same module treats sums in which each nonconstant summand has moving orbit dimension at most one and monodromy generated by unipotents, and the joint moving orbit dimension is at most two. See [the one-dimensional case](../ZilberPink/MOSmall.lean) and [the earlier comparison results](RATIONAL-CURVES.md#sums-with-one-dimensional-moving-domains).

## Height restrictions on a complex curve

Let $Y$ be an irreducible curve in a smooth complex base, and let $V$ have the ternary and isotropy hypotheses on its moving ideals above. Here the fixed part is unrestricted. Write $a(Y)$ for the generic Hodge orbit dimension. Consider points where the orbit dimension is less than $a(Y)-1$.

For fixed $H\in\mathbb R$ and $k\in\mathbb N$ there are finitely many such points $x$ algebraic in the chosen projective coordinates with logarithmic height $h(x)\le H\deg(x)^k$. One may instead require only that $f(x)$ be algebraic and $h(f(x))\le H\deg(f(x))^k$, for a scalar $f$ regular on the base and nonconstant on $Y$. Both degrees are absolute and may be unbounded. Neither the base nor $Y$ has to be arithmetic. The proof reduces to [elliptic counting on curves](COUNTING.md#elliptic-sums-on-curves) independently of the denominator estimate above. See [**finite_projective_of_ternary** and **finite_scalar_of_ternary**](../ZilberPink/TernaryHeight/Curves.lean).

## Reciprocal projections in three coordinates

Let $x,y$ be two different slots among three classical $j$ coordinates. Fix $a\in\mathbb C$ and a polynomial $F\in\mathbb C[X,T]$ of total degree $d>0$ with both $X^d$ and $T^d$ present. Suppose the projection of an irreducible complex curve satisfies

$$
F(x-768,1/(y-a))=0\qquad\text{whenever }y\ne a.
$$

[**reciprocal_optima**](../ZilberPink/Reciprocal/Curves.lean) gives finitely many optimal subvarieties for the sum of the three Legendre variations on any such input curve in their parameter space. No bound on heights or degrees is assumed. For a curve in the space of $j$ invariants, **reciprocal_triple** gives [**MatchCurve**](../ZilberPink/PlaneCurves/Criterion.lean). Its **proper** theorem applies if the period map is proper at an arithmetic level, the triple of modular charts takes its invariants in that curve, and the orbit dimension agrees pointwise with that of the triple. It gives finitely many maximal atypical subvarieties, with union strictly smaller than the base.

The Hecke relation is always imposed on the original $x,y$. Only the equation uses the reciprocal coordinate. [Specialization](../ZilberPink/Reciprocal/Equations.lean) preserves all relevant algebraic solutions away from the pole. For a Hecke match between algebraic invariants with $y\ne a$ and $x$ outside the singular moduli, the [complex estimate](../ZilberPink/Reciprocal/Archimedean.lean) and [finite-place estimate](../ZilberPink/Reciprocal/Denominator.lean) initially depend on the field degree and the Hecke determinant. The equation bounds the degree of a common field by a constant times the absolute degree of $x$. [**SubpowerMatch.first**](../ZilberPink/HeckeRatio/Absorption.lean) uses the elliptic height and isogeny estimates to eliminate the determinant. This bounds $h(x)$ by a polynomial in the absolute degree of $x$. At the pole the bound is on $y$ itself, which is fixed. One projected equation then suffices for the three-slot [curve criterion](../ZilberPink/PlaneCurves/Criterion.lean).

On an arithmetic curve of orbit dimension four in the fourfold Legendre parameter space, with all slots moving, **reciprocal_pairs** gives finitely many points with simultaneous matches between slots 1 and 2 and between slots 3 and 4. Its hypothesis on one pair does not control every other pairing.

### A nonempty finite set of exceptional points

Put $u=j_1-768$, $v=j_2-768$ and $w=j_3-768$. [**quartic_example**](../ZilberPink/Reciprocal/Example.lean) constructs an irreducible arithmetic curve in the Legendre parameter space on which

$$
(257/16-u^4)v^4=1,\qquad (255/16+u^4)w^4=1.
$$

The first equation gives $u^4+v^{-4}=257/16$. In the displayed polynomial in $u,v$, the only term of highest degree is a multiple of $u^4v^4$. It lacks the two pure powers required by the [earlier test on the original coordinates](../ZilberPink/HeckeRatio/Matches.lean). The second gives an example where all three coordinates move. The generic orbit dimension is three. It drops to one at a point where all three classical invariants equal $1537/2$. This point belongs to the finite set where the orbit dimension is less than two. The theorem also gives finiteness of optimal subvarieties relative to this curve. It does not enumerate the exceptional points or assert properness of a period map on this component.

## One boundary point of a curve in a Legendre product

Let $Y$ be an irreducible closed curve in a product of three Legendre parameter lines over $\mathbb C$. Label its classical modular invariants $x,y,z$. In the complex setting below, *ordinary* means that the elliptic curve has no complex multiplication (CM). Suppose along one sequence in $Y$ that

$$
|x|\to\infty,\qquad y\to b,\qquad z\to c.
$$

For the finite limits $b,c$, any one of the following suffices.

- One is a singular modulus, the invariant of an elliptic curve with complex multiplication (CM).
- The two are related by an isogeny.
- They pass the [test using complex conjugation](#two-nonisogenous-ordinary-limits) at every conjugate pair.

[**finite_triple_of_one_pole**](../ZilberPink/BoundaryMatch/Finiteness.lean) gives finiteness of **all source-optimal subvarieties relative to $Y$**. Neither limit has to be an algebraic integer. There is no height cutoff or field-of-definition assumption on the curve. A nontrivial filter eventually in $Y$ suffices. Other branches are unrestricted.

In four positions, suppose the generic Hodge orbit dimension on $Y$ is four and pair the positions as $(0,1)$ and $(2,3)$. Any position may supply the pole. Let $a$ be the finite limit at its partner and $b,c$ the finite limits on the other pair. Use the same test on $b,c$ and impose **BadPlacesCovered**. For every valuation ring $V$ of $\mathbb C$, if $b,c\in V$ then $a\in V$. For example, this holds if $a$ is an algebraic integer or equals $b$. **PairBoundary.finite** gives finitely many points satisfying both isogenies for **this pairing**. The condition is automatic for the triple above by using $y$ as the partner of $x$.

To use `AuxiliaryLimits` or `AuxiliaryLimits.finite`, import [`ZilberPink.BoundaryMatch.Finiteness`](../ZilberPink/BoundaryMatch/Finiteness.lean). The limit conditions use algebraicity and `BadPlacesCovered`. The earlier integral-partner case follows by `BadPlacesCovered.of_integral`.

### Variations on higher-dimensional bases

Let $W$ be a weight-one variation with a [pointwise elliptic presentation](../ZilberPink/EllipticFactorParameters.lean) by finitely many regular Legendre parameters. [**select_dimension_le_period**](../ZilberPink/BoundaryMatch/Variations.lean) bounds the dimension of the algebraic image closure of any selection of parameters on an irreducible input by the period dimension of $W$ on that input. This inequality holds in every dimension.

Now require period dimension at most one on the whole base. One option is to check the boundary conditions above for each triple and paired quadruple whose image closure is a curve over $\overline{\mathbb Q}$, has full generic orbit dimension and has no constant position. Different projections may use different poles. **finiteOptima_of_curve_tests** gives finiteness of the optimal subvarieties in every closed input. The base dimension need not be one.

On each such projection one can also use the [height test](../ZilberPink/PlaneCurves/Criterion.lean) on two positions. Choose any two distinct positions of a triple or one of the two specified pairs of a quadruple. The test bounds the height of at least one coordinate on non-CM algebraic matches, up to a finite exceptional set. Different projections may use different tests.

For example, let $x,y$ be the classical $j$-invariants. Suppose on the projected curve

$$
P(x-768)\,Q(y-768)=c
$$

for monic $P,Q\in\mathbb Z[X]$ of the same positive degree and $c\in\mathbb Z\setminus\{0\}$. [**BalancedProduct.matched**](../ZilberPink/PlaneCurves/Products.lean) supplies the height test with no finite exceptional set. For isogenous elliptic curves without CM and algebraic $x$, the absolute logarithmic height of $x$ is bounded by a polynomial in $[\mathbb Q(x):\mathbb Q]$. The constants may depend on the equation. The proof uses integrality at finite places and an archimedean estimate with a root of $1/P(x-768)$ of order the common degree. It gives no height bound for arbitrary isogeny matches.

Two extensions in the [variation theorem](../ZilberPink/BoundaryMatch/Variations.lean) account for fixed parts.

- **CurveTests.with_fixed** permits adjoining a weight-one summand of period dimension zero. No elliptic presentation or orbit-dimension bound for this summand is needed.
- **CurveTests.bku** applies to an integral variation $V$ of arbitrary rank and pure weight if $W$ locally represents the moving adjoint of a monodromy splitting of $V$. At a domain level containing monodromy with proper period map, the atypical locus is a proper Zariski-closed subset equal to the union of finitely many maximal atypical members. This includes the singularity test on the whole period image. Arithmetic levels are allowed. **bku_of_curve_tests** gives the conclusion for $W$ itself.

Adjoining a constant copy of one fiber creates no new moving projections. The proof uses the existing [finite sampling argument](../ZilberPink/FrozenOneOptima.lean) to handle interactions with the fixed part. It does not assert that an arbitrary variation admits the required elliptic presentation.

### An exceptional point on a curve with simultaneous poles

[**endpoint_example**](../ZilberPink/BoundaryMatch/Example.lean) gives a component over $\overline{\mathbb Q}$ satisfying

$$
8xy^2=8x^2-1,\qquad 4(1-x)z^2=(3-4x)x,
$$

where $x,y,z$ are the three invariants minus $1728$. As $x$ approaches zero, $|y|$ tends to infinity and $z$ tends to zero. The two finite invariants both approach the CM value $1728$. As $x$ tends to infinity all three invariants become unbounded. On this component none of the six ordered pairs passes the earlier global test with a finite set of limiting values or the tests using pure powers of the coordinates or their reciprocals.

At $x=y=z=1/2$, the three invariants are ordinary. The orbit dimension drops from three to one. The locus of losses of at least two is thus nonempty, and the theorem proves it finite. Lean does not compute its cardinality.

### Two nonisogenous ordinary limits

A second test works even when both centers are ordinary and nonisogenous. For **every** embedding of the pair, represented in Lean by a field automorphism $\sigma$ of $\mathbb C$, require Hecke correspondences of positive determinants $R,S$ from $\sigma b$ and $\sigma c$ to their respective complex conjugates with $RS$ nonsquare. The determinants may vary with $\sigma$.

[**independent_centers**](../ZilberPink/BoundaryMatch/Centers.lean) checks this test with

$$
b=3456,\qquad c=(37568+158464\mathrm i)/25.
$$

Both are ordinary. They are unrelated by isogeny, $b$ is integral, and the determinants are $1,2$. This example checks the condition on the limiting values alone.

### Why one boundary point suffices

1. On an arithmetic curve, plane equations give finitely many possible finite limits at a zero of $1/j_i$. The limits are algebraic. Choose linear projections that distinguish the specified tuple. On a monic plane equation, [polynomial interpolation](../ZilberPink/PoleCurve/Interpolation.lean) gives a rational function with a pole at the chosen point, bounded outside each neighborhood of it. Several branches can meet there. [Pulling it back](../ZilberPink/PoleCurve/Parameter.lean) gives a parameter $t$ with finite fibers. Large $|t|$ forces all four limits simultaneously. The finitely many omitted points may be assigned $t=0$.
2. The [finite-place argument](#uniform-control-at-the-finite-places) supplies one denominator for $t$ outside a finite collection of correspondences. At archimedean places use the second isogeny. For [two CM centers](../ZilberPink/BoundaryMatch/Contact.lean), the first nonzero term of a plane equation in disk coordinates controls the possible rotations. For an [ordinary center](../ZilberPink/BoundaryMatch/Ordinary.lean), the proof uses the library's [quantitative Schneider estimate](../ZilberPink/SchneiderConclusion.lean). In the [conjugation test](../ZilberPink/BoundaryMatch/Conjugate.lean), two nearby fractional linear maps have determinants in different square classes. Cross multiplication gives a nonzero integer quadratic at the ordinary period.
3. Remove the finitely many points on correspondences of bounded index where generic independence is needed. [Separation at every embedding](../ZilberPink/BoundaryMatch/Height.lean) bounds the logarithmic height of $t$ by a polynomial in the logarithm of the second determinant. A [plane equation transfers this to the moving invariant](../ZilberPink/BoundaryMatch/Matches.lean). The [index estimate](../ZilberPink/PlaneCurves/Transport.lean) and [finiteness at controlled height](../ZilberPink/ModularCurves/ComplexHeight.lean) finish the argument. Existing reductions handle nonarithmetic projections, constant slots and smaller orbit dimensions.

### Uniform control at the finite places

For the classical isogeny relation on Tate parameters, see [Daw and Orr, Proposition 4.6 and its proof](https://arxiv.org/pdf/2208.06338#page=21), which cites Tate's theorem on isogenies. The Lean argument works with the modular equations directly.

- **The local parameter.** Over $\mathbb C_p$, the [inverse series](../ZilberPink/BoundaryMatch/Series.lean) gives a unique continuous choice of $q(x)$ for $|x|_p>1$. Its norm is $1/|x|_p$. After clearing powers of the parameter, [integral expansions](../ZilberPink/BoundaryMatch/Expansion.lean) transfer the complex modular polynomial identity to the open disk. For embedded algebraic $x,y$ of norm greater than one, [**Tate.correspondence**](../ZilberPink/BoundaryMatch/Hecke.lean) identifies a match of positive determinant $N$ with the existence of $a,d>0$ such that $ad=N$ and $q(x)^a=q(y)^d$. This convention includes nonprimitive matrices.
- **A fixed determinant.** Near two finite limits of norm greater than one, the norms of both parameters are constant. Whenever there is a match, these norms fix the exponent ratio $a/d$. For its reduced exponents $r,s$, the quotient $q(x)^r/q(y)^s$ is a root of unity. Distinct roots of unity are uniformly separated in $\mathbb C_p$ for each fixed prime $p$. By continuity, a sufficiently small neighborhood admits at most one such root, so [one positive determinant works throughout it](../ZilberPink/BoundaryMatch/LocalBounds.lean). At two poles with $y^n/x^m$ tending to a unit, the norms again fix the exponent ratio, and $xq(x)$ and $yq(y)$ approach one. Now use $q(x)^m/q(y)^n$ with the original exponents. This root of unity approaches the prescribed unit. The **least** determinant is therefore bounded, although a pair can still satisfy correspondences of arbitrarily large determinant.
- **Uniformity in the points.** On the arithmetic curve the limits are algebraic, with finitely many conjugates and bad primes. A match preserves membership in each valuation ring. At a prime where the first finite partner has a nonintegral limit, **BadPlacesCovered** makes one limit of the second pair nonintegral. If the other is integral, a match cannot approach both. If both are nonintegral, the preceding local result yields a small correspondence. [Simultaneous control of primes and conjugates](../ZilberPink/BoundaryMatch/Primes.lean) and the [fiber equations](../ZilberPink/BoundaryMatch/Denominators.lean) give integers $D>0,E\ge0$. For points satisfying both isogeny relations and avoiding the correspondences of determinant $1,\ldots,E$ on the tested pair, $Dt$ is an algebraic integer. With two poles, the tested pair is the two divergent coordinates. With one pole, it is the two finite coordinates. The constants are existential.

## Two divergent invariants on a modular triple

Let $Y$ be an irreducible closed curve in a product of three Legendre lines. Use distinct slots with $j$-invariants $x,y,z$. It suffices to find a sequence on $Y$ and positive integers $m,n$ such that along the sequence

$$
|x|,|y|\longrightarrow\infty,\qquad
z\longrightarrow b,\qquad y^n/x^m\longrightarrow 1,
$$

where $b$ is any complex number outside the set of singular moduli. A root of unity as the last limit works by increasing both exponents. [SharedPole.finite_triple](../ZilberPink/BoundaryMatch/SharedPole.lean) gives finiteness of **all source-defect optima** in $Y$. Its hypothesis allows any nontrivial filter witnessing these limits. It imposes no condition on the field of definition of $Y$ or on the other branches. For a [CM limit](#two-poles-and-a-cm-limit), no ratio hypothesis is needed. The [preceding example](#an-exceptional-point-on-a-curve-with-simultaneous-poles) used a different branch with only one pole.

### A family with no single pole

Take any complex $b$, for instance [3456](../ZilberPink/BoundaryMatch/Centers.lean), and any $D\in\mathbb C^\times$. Put $X=x-b$, $Y'=y-b$, $Z=z-b$. Impose

$$
X+Y'+Z=0,\qquad XY'Z=D.
$$

[CenteredCubic](../ZilberPink/BoundaryMatch/Cubic.lean) proves that the locus is nonempty. Each irreducible component is a curve on which all three invariants vary and the generic Hodge orbit has dimension three. `finite_all_centers` proves for **every complex center** that every closed subset of the locus has only finitely many optima. This uses the [two-pole CM theorem](#two-poles-and-a-cm-limit) for singular moduli. On a moving component, approach $z=b$. Then $|XY'|\to\infty$ and $X+Y'\to0$. Both diverge and $y^2/x^2\to1$. Permuting the slots gives the other branches. The sum equation rules out divergence of just one invariant while the other two stay bounded.

### The two isogeny degrees

Consider the arithmetic case where $Y$ is defined over $\overline{\mathbb Q}$, all three slots vary and $a(Y)=3$. The finite non-CM limit $b$ is then algebraic. Take matches from $z$ to $x$ and $y$ of positive determinants $M$ and $N$. The [correspondence](../ZilberPink/CMHeckeValues.lean) uses integral Möbius matrices and requires no primitivity. Exclude the fixed determinant $mn$ between $x$ and $y$, which costs finitely many points.

1. A [logarithm near the cusp](../ZilberPink/BoundaryMatch/CuspLog.lean) shows that $m\tau_x-n\tau_y$ is close to an integer for suitable period lifts. Express both periods as fractional linear functions of a period lifting $z$. Clearing denominators gives an integer quadratic. If it vanishes identically, there is a match of determinant $mn$ between the two divergent invariants.
2. At a fixed lift of $b$, the ordinary-period estimate for a nonzero integer quadratic gives the [lower bound](../ZilberPink/BoundaryMatch/CuspGap.lean)
   $$
   \max\{1/|x|,1/|y|,|z-b|,|y^n/x^m-1|\}
   \ \ge\ \exp\!\big[-C(1+\log\max(M,N))^{72}\big].
   $$
   The constant is uniform over the finitely many conjugates of $b$. The estimate applies away from the fixed correspondence and with both $x,y$ nonzero.
3. For an arithmetic curve a single auxiliary parameter with finite fibers enforces the four limits. The match with $z$ and, where necessary, the simultaneous poles give the same uniform denominator conclusion as above. At each complex embedding the fiber equation of whichever error is largest bounds the parameter there. This bounds its **logarithmic** height by a polynomial in $\log\max(M,N)$. Partition the points according to which pair has the larger *minimum* determinant. On each part the bound now works for every determinant of the chosen pair, so the one-pair height argument applies.

### Two poles and a CM limit

On a complex algebraic curve in $Y(1)^3$, suppose two distinct coordinates tend to infinity along one branch and the third tends to a singular modulus $b$. Assume there is a point with three distinct non-CM isogeny classes. Then **only finitely many points have at most one non-CM class**. There is no hypothesis on the limiting ratio of powers, on the rate at which the third coordinate approaches $b$, or on the field of definition of the curve. The full-tuple premise matters. For instance $(t,t,b)$ has a simultaneous pole with CM limit and at most one non-CM class everywhere. For the classical result over $\overline{\mathbb Q}$ see [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3).

The [Lean statements](../ZilberPink/BoundaryMatch/DoublePole.lean) use a nontrivial filter to express the simultaneous limits. They do not require or compute pole orders on a smooth compactification.

- `CMDoublePole.finite_classes` gives the assertion in affine $j$-coordinates. By `exists_full_tuple_iff`, the three-class hypothesis is equivalent to excluding a coordinate constantly CM and any fixed positive-determinant Hecke correspondence holding identically between distinct slots. The correspondences use integral period matrices, which need not be primitive.
- `finite_triple_of_two_poles_cm` and `CMDoublePole.finite_over` prove finiteness of optima on Legendre curves and their closed inputs over the invariant curve, without the three-class hypothesis.
- `CMDoublePole.modular` applies to a variation in any source dimension with three upper half-plane charts mapping to the curve. The point Hodge orbit dimension must equal the number of non-CM isogeny classes at every point.

Here is how the proof avoids a contact assumption. It suffices to handle ordinary matches on an arithmetic curve with full generic rank and all slots moving, as in the non-CM argument.

1. An [algebraic equation for the divergent coordinates](../ZilberPink/BoundaryMatch/AlgebraicRates.lean) gives positive $m,n$ and a nonzero algebraic limit $\lambda$ of $y^n/x^m$ along a finer filter. If $\lambda$ has infinite multiplicative order, use [separation of its logarithm](../ZilberPink/BoundaryMatch/CuspRatios.lean) from algebraic combinations of a quadratic lift of $b$. Otherwise raise the two powers to make the limit one.
2. In the latter case, write $\eta$ for the logarithm of the corresponding quotient of nome powers, near one. For a lift $u$ of $b$, the [modular derivative identity](../ZilberPink/BoundaryMatch/LeadingTerm.lean) gives an exponent $e$ dividing six. Locally $(j(p)-b)^e=(2\pi i(p-u))^6 F(p)$, where $F(u)$ is a nonzero algebraic multiple of the modular discriminant at $u$.
3. Suppose no exponential bound in a polynomial of the log isogeny degrees works. Along an ultrafilter, all the boundary errors then decay faster than the reciprocal of every such bound. [Truncation and elimination](../ZilberPink/BoundaryMatch/CuspJets.lean) force the projective ratio $[\eta^6:(z-b)^e]$ close to a fixed algebraic value at the same scale. The [CM discriminant estimate](../ZilberPink/BoundaryMatch/QuadraticCenters.lean) rules this out, including at zero and infinity, after excluding the fixed correspondence of determinant $mn$. The exponent can be chosen after fixing the conjugate of $b$ along the ultrafilter.
4. This controls a parameter with finite fibers in every archimedean embedding. Integrality of the singular modulus controls its denominators. The [two-index height argument](../ZilberPink/BoundaryMatch/SharedPole.lean) gives finiteness.

For a finite **non-CM** limit the earlier power-ratio hypothesis still applies. The argument here does not establish finiteness on every modular curve.

### A CM limit with an extra condition

The earlier [local separation estimate](../ZilberPink/BoundaryMatch/Ramification.lean), `contact_gap`, is still useful when there is extra contact. It uses a fixed exponent of 72 in the cost. The original `ContactPole.finite_triple` now follows directly from the [theorem without a rate hypothesis](#two-poles-and-a-cm-limit). The earlier contact condition is as follows. Along the branch require $z\ne b$ and
$$
\frac{x^{-e}}{z-b},\qquad \frac{y^{-e}}{z-b},\qquad
\frac{(y^n/x^m-1)^e}{z-b}\ \longrightarrow\ 0 .
$$
Here $e$ is a positive integer. For each conjugate $b'$ of $b$ require a quadratic lift $u$ in the upper half-plane with $j(u)=b'$ and $|j(p)-b'|=O(|p-u|^e)$ near $u$. Every CM center admits $e=1$. The Lean definition uses total division. On a moving curve the points with $z=b$ have finite preimage and can be removed when approaching the pole.

The integer quadratic from the cusp estimate can vanish at $u$. If it does, its two roots are $u,\overline u$. Its absolute value at a nearby $p$ is then bounded below by a constant times $|p-u|$. Otherwise there is a lattice lower bound at $u$. This gives separation for the three displayed ratios and $z-b$. At $b=0$ the modular invariant vanishes to order at least three at the elliptic point. On the centered cubic, $z=D/(xy)$ and $x+y=-z$ give the required limits for $e=3$, $m=n=2$.

### Two poles with unrestricted third coordinate

Let $C$ be an irreducible complex algebraic curve in $Y(1)^3$. Suppose two different coordinates $x,y$ satisfy
$$
 |x|\longrightarrow\infty,\qquad y^n/x^m\longrightarrow\zeta
$$
along a sequence in $C$, for positive integers $m,n$ and a root of unity $\zeta$. The third coordinate may have a finite limit, diverge or have no specified limit.

- If some point of $C$ represents three distinct non-CM isogeny classes, [`JUnityPole.finite_classes`](../ZilberPink/ModularCusp/Triples.lean) gives finitely many points representing at most one. Dropping the full-rank hypothesis would admit the diagonal, where every point qualifies.
- `JUnityPole.finite_over` gives finitely many source-defect optima on each irreducible Legendre lift over $C$, without the full-rank hypothesis. The [proper-map conclusion](../ZilberPink/ModularCusp/Shifts.lean) applies to variations with the modular ranks described below.

Pass to a subsequence on which the third coordinate has a limit in $\mathbb P^1$. The finite CM and finite non-CM cases use earlier criteria. If the third coordinate diverges, on the arithmetic curve pass to a further power ratio with an algebraic limit. A [limit of infinite order](../ZilberPink/ModularCusp/PowerRatios.lean) gives separation of a logarithm from a quadratic expression. For two torsion limits, [cusp expansions](../ZilberPink/ModularCusp/Germs.lean) and [comparison of two quadratic equations](../ZilberPink/ModularCusp/QuadraticJets.lean) give separation. The [height argument](../ZilberPink/ModularCusp/Triples.lean) uses one pair for the denominator and both pairs at the complex places. [Prior results](#prior-results-and-limits-of-the-proof) include the general triple theorem claimed in two preprints.

### Prior results and limits of the proof

For irreducible curves over $\overline{\mathbb Q}$ in $Y(1)^3$ outside proper special subvarieties, see [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3) for two poles with a CM limit, without any rate condition, and one pole with two CM limits. See [Daw, Orr and Papas, Theorem 1.3](https://arxiv.org/pdf/2510.09603#page=4) for one pole with isogenous finite limits.

The reduction handles nonarithmetic curves, constant slots, smaller generic ranks and CM exceptions separately. Preprints by [Papas](https://arxiv.org/abs/2611.39180) and [Jaswal](https://manvirjaswal.github.io/papers/zilber-pink-y13/) claim the classical unlikely-intersection theorem for all curves in $Y(1)^3$. Neither proof is imported here.

These criteria leave open projections for which neither a qualifying boundary point nor the required height bound is known. They do not give the [isolated-point estimate](ISOLATION.md) for general integral variations.

## A common cusp in any modular power

Let $C\subset Y(1)^d$ be an irreducible complex algebraic curve. Write $j_i$ for its coordinate functions. Suppose that along a sequence in $C$ there is a parameter $x$ with $|x|\to\infty$ and there are **distinct rational constants** $c_i$ such that
$$
  x(j_i-x-c_i)\longrightarrow0\qquad\text{for every }i.
$$
No global parametrization is required. One may use any coordinate as $x$ after subtracting its offset. Lean uses a nontrivial filter, which allows passing to the projections and lifting to the Legendre cover.

Count the isogeny classes of the non-CM elliptic curves represented by the coordinates of a point. CM coordinates contribute nothing. For example, two disjoint isogenous pairs among four coordinates give at most two classes.

- [`JShiftPole.full` and `JShiftPole.finite_drops`](../ZilberPink/ModularCusp/Shifts.lean) prove that the count reaches $d$ and that **only finitely many points have count at most $d-2$**. There is no bound on the isogeny degrees in the hypotheses. The Lean inequality is written as count plus two at most $d$.
- `JShiftPole.finite_over` proves finiteness of source-defect optima relative to any irreducible Legendre subvariety above $C$.
- `JShiftPole.proper` and `JUnityPole.proper` give finiteness of maximal atypical members and a proper atypical locus in the [coordinate model](../SCOPE.md). The period map must be proper at the specified arithmetic level, which must contain the monodromy. Supply [holomorphic upper half-plane charts](../ZilberPink/UpperChartsDefs.lean) with transitions in $\mathrm{SL}_2(\mathbb Z)$. On the entire smooth base their modular tuple must lie in $C$ and its class count must equal the pointwise Hodge orbit dimension. The base may have arbitrary dimension. For the elliptic sums of these charts the rank identity is automatic. The `system` theorems give [finiteness of optima on all closed inputs](../ZilberPink/PullbackZilberPink.lean) for those sums.

**Example.** Take $v^2(x^3+1)=1$ and $j_i=x+i(1+v)$ for $i=0,1,2,3$. As $|x|\to\infty$, $|xv|\to0$. [The example](../ZilberPink/ModularCusp/Example.lean) includes both choices of $v$. At $x=0,\ v=-1$ all four coordinates coincide. Classically the family comes from a curve of genus one, since setting $w=1/v$ gives $w^2=x^3+1$. Lean rules out a rational choice of $v$ as a function of $x$. The genus calculation is outside the Lean proof. This example also admits an approach by [plane equations for pairs](../ZilberPink/HeckeRatio/Matches.lean).

**Why two terms matter.** Two lost classes have a witness on at most four slots. On three slots the preceding pole criterion applies. On four slots only two disjoint matches remain. The [period lifts](../ZilberPink/ModularCusp/Periods.lean) give two monic quadratics with coefficients of controlled algebraic height. If the approach to the cusp were too fast for the determinants, those quadratics, written in the same coordinate, would coincide. Write the four offsets as $0,a,e,e+b$. The [first-order comparison](../ZilberPink/ModularCusp/TranslatedJets.lean) then forces $2e+b=a$. Even when the two pair sums agree, the second-order slope is $e(e+b)\ne0$. Its product with the imaginary part of the period is unbounded. The remaining imaginary terms stay bounded. This gives a [uniform separation estimate](../ZilberPink/ModularCusp/PairBounds.lean) for the two correspondences. The [four-slot proof](../ZilberPink/ModularCusp/FourSlots.lean) bounds the height of a parameter with finite fibers and applies the library’s counting theorem.

**Attribution.** [Daw and Orr, Theorem 1.3](https://arxiv.org/pdf/2208.06338#page=2) prove the classical unlikely-intersection theorem for Hodge-generic curves defined over $\overline{\mathbb Q}$ whose closure contains $(\infty,\ldots,\infty)$, without any offset condition. Their [Theorem 1.8](https://arxiv.org/pdf/2208.06338#page=4) treats heights with two modular relations. For the treatment of transcendental points and curves see [Pila, §7](https://arxiv.org/pdf/1508.05050#page=11). The contribution here is a Lean proof for the more restricted boundary data, including the passage to complex curves and the conclusions for associated variations. There is no claim of mathematical priority.
