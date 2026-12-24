# Projector denominators and curves in powers of the modular line

The [isolated point estimate](ISOLATION.md) asks for a bound uniform in exceptional points. Here the arithmetic estimate grows with the cost of equations. Separate arguments give finiteness without a cutoff for certain systems with moving orbit dimension at most two and for [reciprocal projections](#reciprocal-projections-in-three-coordinates) of modular triples. See [prior work](RATIONAL-CURVES.md#prior-work) for results in the literature with wider scope.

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

Let $Y$ be an irreducible curve in a product of three Legendre parameter lines over $\mathbb C$. Write $j_i$ for the classical invariant in position $i$. Suppose along a sequence in $Y$ that

- $|j_i| \to \infty$ and $j_p \to a$, where $a$ is an algebraic integer.
- $j_u \to b$ and $j_v \to c$ for distinct positions $u,v$. At least one of $b,c$ has complex multiplication (CM), or they are related by an isogeny. There is also a [test using complex conjugation](#two-nonisogenous-ordinary-limits).

The positions can repeat between the two tests. For triples, $p$ is one of $u,v$. [**BoundaryPoint.finite_triple**](../ZilberPink/BoundaryMatch/Finiteness.lean) gives finiteness of **all optimal subvarieties relative to $Y$**. There is no height cutoff or field-of-definition assumption on $Y$. The statement allows any proper filter eventually in $Y$, so it also works without choosing a sequence. There is no restriction on any other way of approaching infinity.

For four positions the conclusion is different. Suppose the generic orbit dimension on $Y$ is four. Pair the positions as $(0,1)$ and $(2,3)$. The pole may occur at any position. Test its partner for integrality and the other pair for the conditions on $b,c$. **PairBoundary.finite** gives finitely many points satisfying both isogenies for **this pairing**. Other pairings and triples need their own tests.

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
2. Integrality of $a$ at finite places and the first isogeny imply that one integer clears the denominators of $t$ on the relevant points. At archimedean places use the second isogeny. For [two CM centers](../ZilberPink/BoundaryMatch/Contact.lean), the first nonzero term of a plane equation in disk coordinates controls the possible rotations. For an [ordinary center](../ZilberPink/BoundaryMatch/Ordinary.lean), the proof uses the library's [quantitative Schneider estimate](../ZilberPink/SchneiderConclusion.lean). In the [conjugation test](../ZilberPink/BoundaryMatch/Conjugate.lean), two nearby fractional linear maps have determinants in different square classes. Cross multiplication gives a nonzero integer quadratic at the ordinary period.
3. Remove the finitely many points on correspondences of bounded index where generic independence is needed. [Separation at every embedding](../ZilberPink/BoundaryMatch/Height.lean) bounds the logarithmic height of $t$ by a polynomial in the logarithm of the second determinant. A [plane equation transfers this to the moving invariant](../ZilberPink/BoundaryMatch/Matches.lean). The [index estimate](../ZilberPink/PlaneCurves/Transport.lean) and [finiteness at controlled height](../ZilberPink/ModularCurves/ComplexHeight.lean) finish the argument. Existing reductions handle nonarithmetic projections, constant slots and smaller orbit dimensions.

## Two divergent invariants on a modular triple

Let $Y$ be an irreducible closed curve in a product of three Legendre lines. Use distinct slots with $j$-invariants $x,y,z$. It suffices to find a sequence on $Y$ and positive integers $m,n$ such that along the sequence

$$
|x|,|y|\longrightarrow\infty,\qquad
z\longrightarrow b,\qquad y^n/x^m\longrightarrow 1,
$$

where $b$ is an algebraic integer that is **not** a singular modulus. A root of unity as the last limit works by increasing both exponents. [SharedPole.finite_triple](../ZilberPink/BoundaryMatch/SharedPole.lean) gives finiteness of **all source-defect optima** in $Y$. Its hypothesis allows any nontrivial filter witnessing these limits. It imposes no condition on the field of definition of $Y$ or on the other branches. The [preceding example](#an-exceptional-point-on-a-curve-with-simultaneous-poles) used a different branch with only one pole.

### A family with no single pole

Take any such $b$, for instance [3456](../ZilberPink/BoundaryMatch/Centers.lean), and any $D\in\mathbb C^\times$. Put $X=x-b$, $Y'=y-b$, $Z=z-b$. Impose

$$
X+Y'+Z=0,\qquad XY'Z=D.
$$

[CenteredCubic](../ZilberPink/BoundaryMatch/Cubic.lean) proves that the locus contains a curve on which all three invariants vary and the generic Hodge orbit has dimension three. Every closed subset of the locus has only finitely many optima. On a moving component, approach $z=b$. Then $|XY'|\to\infty$ and $X+Y'\to0$. Both diverge and $y^2/x^2\to1$. Permuting the slots gives the other branches. The sum equation rules out divergence of just one invariant while the other two stay bounded.

### The two isogeny degrees

When all three slots vary and $a(Y)=3$, take matches from $z$ to $x$ and $y$ of positive determinants $M$ and $N$. The [correspondence](../ZilberPink/CMHeckeValues.lean) uses integral Möbius matrices and requires no primitivity. Exclude the fixed determinant $mn$ between $x$ and $y$, which costs finitely many points.

1. A [logarithm near the cusp](../ZilberPink/BoundaryMatch/CuspLog.lean) shows that $m\tau_x-n\tau_y$ is close to an integer for suitable period lifts. Express both periods as fractional linear functions of a period lifting $z$. Clearing denominators gives an integer quadratic. If it vanishes identically, there is a match of determinant $mn$ between the two divergent invariants.
2. At a fixed lift of $b$, the ordinary-period estimate for a nonzero integer quadratic gives the [lower bound](../ZilberPink/BoundaryMatch/CuspGap.lean)
   $$
   \max\{1/|x|,1/|y|,|z-b|,|y^n/x^m-1|\}
   \ \ge\ \exp\!\big[-C(1+\log\max(M,N))^{72}\big].
   $$
   The constant is uniform over the finitely many conjugates of $b$. The estimate applies away from the fixed correspondence and with both $x,y$ nonzero.
3. For an arithmetic curve a single auxiliary parameter with finite fibers enforces the four limits. The finite-place bound uses the match with $z$ and integrality of $b$. At each complex embedding the fiber equation of whichever error is largest bounds the parameter there. This bounds its **logarithmic** height by a polynomial in $\log\max(M,N)$. Partition the points according to which pair has the larger *minimum* determinant. On each part the bound now works for every determinant of the chosen pair, so the one-pair height argument applies.

The reduction handles nonarithmetic curves, constant slots, smaller generic ranks and CM exceptions separately. [Papas](https://arxiv.org/abs/2611.39180) treats the classical unlikely-intersection problem for all curves in $Y(1)^3$ in a preliminary preprint. The Lean result here uses a specific boundary hypothesis and does not import that preprint.

These criteria leave open projections for which neither a qualifying boundary point nor the required height bound is known. They do not give the [isolated-point estimate](ISOLATION.md) for general integral variations.
