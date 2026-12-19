# Complex multiplication in the Legendre family

[Examples and their Hodge loci](EXAMPLES.md) · [Conjecture and scope](SCOPE.md) · [Axiom audit](Audit.lean)

The [shifted pair](#the-shifted-legendre-pair) and the [fractional linear pair](#a-rational-curve-with-exactly-two-numerical-exceptions) satisfy the analytic Zilber–Pink conclusion in this library. A [criterion for equations in two modular invariants](#two-equations-at-infinity) gives more examples. In each case the arithmetic step is finiteness of simultaneous complex multiplication (CM). This is a special case of the classical André–Oort theory for modular curves. See André's result for the modular square and [Pila's theorem for arbitrary powers](https://annals.math.princeton.edu/2011/173-3/p11). The Lean arguments below prove the stated cases directly. They give no proof for arbitrary products of modular curves or arbitrary integral variations.

## Elliptic periods and integral modular values

Throughout this discussion $x\ne 0,1$ is the Legendre parameter. The period in the middle chart is $\tau(x)=i K(1-x)/K(x)$. Here the argument of $K$ is the square of the modulus. The other two charts first replace $x$ by $x/(x-1)$ and by $(1-x)/(-x)$, respectively. The set [`exceptional`](ZilberPink/LegendreExceptions.lean) consists of parameters whose chosen period satisfies a monic rational quadratic equation. All the chosen periods lie in the upper half-plane.

Write $q=e^{\pi i\tau}$ and $U(t)=\prod_{n\ge 1}(1-t^n)^{24}$, so that $\Delta(\tau)=q^2 U(q^2)$. [`Delta.unit_asymptotic`](ZilberPink/LegendreDeltaProduct.lean) shows that truncating $U$ after $N$ factors gives error $o(t^N)$ at zero for every $N$. For the period of the middle chart, [`Delta.h_tau`](ZilberPink/LegendreDeltaIdentity.lean) proves

$$
4096\,\frac{\Delta(2\tau(x))}{\Delta(\tau(x))}=\frac{16x^2}{1-x}.
$$

The proof glues the discriminant quotient across the three charts. The nome extends across zero with positive vanishing order $m$. Dividing the glued function by $(x^2/(1-x))^m$ gives an entire function, bounded at infinity by symmetry. It is constant. Differentiating the product identity at zero gives $m=1$ and leading nome coefficient $1/16$.

In all three charts [`Delta.J_patch`](ZilberPink/LegendreDeltaInvariant.lean) identifies [`Delta.J`](ZilberPink/CMInvariant.lean) plus 768 with

$$
j(x)=256\,\frac{(1-x+x^2)^3}{x^2(1-x)^2}.
$$

For classical conventions on the nome, the elliptic integrals and the modular functions, see [NIST DLMF §23.15](https://dlmf.nist.gov/23.15). The symbol `Delta.J` in Lean denotes the shifted invariant.

[`Modular.homeomorph`](ZilberPink/LegendreModularInvariant.lean) identifies the topological quotient of the upper half-plane by $\mathrm{SL}_2(\mathbb Z)$ with $\mathbb C$ via `Delta.J` plus 768. The [rational j-function](ZilberPink/LegendreModularFiber.lean) is open and onto, and the six puncture permutations account for all parameters in a fiber. These parameters give the same period class, yielding a continuous section. Its image is closed by Hausdorffness and open because the period derivative never vanishes. Connectedness gives surjectivity. Consequently [`Delta.J_eq_iff`, `Delta.exists_period` and `exceptional_iff_singular_modulus`](ZilberPink/LegendreModularOrbits.lean) give orbit separation, realization of every period modulo integral transformations and the exact imaginary-quadratic criterion.

[`exceptional_integral_j`](ZilberPink/LegendreDeltaIntegral.lean) uses [`Delta.integral_J`](ZilberPink/CMIntegral.lean). Compare [Zagier, *Elliptic Modular Forms and Their Applications*, Proposition 24 and its corollary](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=69). The [monic equation](ZilberPink/LegendreDeltaDenominator.lean) for $t=16x$ is

$$
(t^2-16t+256)^3-j(x)t^2(16-t)^2=0.
$$

For every exceptional $x$, the numbers $16x,16/x,16/(1-x)$ are algebraic integers. The rational exceptional parameters are exactly $-1,1/2,2$.

## Arithmetic graphs in the elliptic square

Consider $y=ax+b$ with $a\ne0$ and both parameters different from 0 and 1. [`AffineGraph.curve`](ZilberPink/LegendreDeltaLines.lean) is the closed irreducible graph in the punctured square. Either of the following [obstructions](ZilberPink/LegendreDeltaObstruction.lean) excludes simultaneous exceptional parameters.

* $a$ is an algebraic integer and $16b$ is not.
* $b=0$ and at least one of $256a,256/a$ is not an algebraic integer.

The first condition uses $16y-a(16x)=16b$. The second uses $(16y)(16/x)=256a$ and $(16x)(16/y)=256/a$. Examples are $y=x+1/3$ and $y=3x$.

For algebraic $a,b$ satisfying either condition, [`AffineGraph.arithmetic_curve`](ZilberPink/LegendreDeltaExamples.lean) gives a curve defined over the algebraic numbers, of source and period dimension one and generic orbit dimension two. The graph itself is its only optimum. The numerical locus of the rank-four system on the parameter line is empty. The combined sheaf criterion has the finite-union conclusion at every domain level containing monodromy. Every regular pullback to a smooth model has this conclusion at its own arithmetic levels. The obstruction does not decide finiteness for all arithmetic curves.

## Large-prime congruences

For every finite set $S$ of complex algebraic integers, [`CM.exists_threshold`](ZilberPink/CMGaloisThreshold.lean) gives a bound $B$ depending on $S$. If $x,y\in S$, $p>B$ is prime and $((x^p-y)(x-y^p))^n/p$ is integral for some $n\ge0$, a field automorphism of $\mathbb C$ takes $x$ to $y$. Indeed, [reduction in characteristic $p$](ZilberPink/CMGaloisReduction.lean) identifies one of the residues with the $p$-th power of the other. Every integral polynomial vanishing on the first then vanishes on the second modulo that prime. A nonzero value of the first minimal polynomial at the second survives all sufficiently large primes, by clearing the denominator of its inverse. The resulting [conjugacy](ZilberPink/CMGaloisRoot.lean) extends from the algebraic numbers to the complex field. The theorem gives no numerical value for the threshold.

[Integrality of imaginary quadratic values](ZilberPink/CMIntegral.lean) uses an integral matrix of nonsquare determinant fixing the period. The product of the differences of the invariant and its transforms over the triangular representatives vanishes there. Unequal pole orders within each difference give an invertible leading coefficient. [Successive subtraction of powers of the invariant](ZilberPink/CMGenerator.lean) produces a polynomial over the algebraic integers. Dividing by the leading coefficient gives a monic equation.

For odd prime $p$, let $X=J(z)$ and $Y=J(pz)$, where $z$ lies in the upper half-plane and both values are integral. [Lean proves the displayed divisibility](ZilberPink/CMMixedCongruence.lean) for the number $n$ of triangular representatives of determinant $p$. Compare [Cox, §11, Theorem 11.18](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=246) on Kronecker's congruence. Here Frobenius on the expansions at infinity makes one of the two differences divisible by $p$ on each sheet. Passing to an invariant product and subtracting its principal part gives the specialized assertion. No irreducibility or integral modular polynomial theorem is imported.

At fixed discriminant $-m$, reduction gives only finitely many modular values, including the values obtained from imprimitive quadratic equations. Starting with a primitive equation, [two changes of variables and prime steps](ZilberPink/CMClassPrincipal.lean) reach the principal period $((m\bmod 2)+i\sqrt m)/2$ using only primes above the threshold. Thus [values from primitive equations of the same discriminant are conjugate](ZilberPink/CMConjugacy.lean).

## Bounding a joint Galois orbit

The [index](ZilberPink/CMParameterIndex.lean) is the least positive absolute discriminant of a primitive equation for a chosen period at an exceptional parameter. There are finitely many parameters up to any index bound. The largest index $m$ in the union of the two coordinate orbits occurs at a conjugate of one coordinate. A further automorphism takes its modular value to the principal value at $m$. The other coordinate still has index at most $m$. [This argument](ZilberPink/CMOrbitBounds.lean) avoids assuming that an automorphism preserves the index.

The [principal absolute j-value](ZilberPink/CMDominantGrowth.lean) grows faster than any power of $m$. For a [different value of index at most $m$](ZilberPink/CMDominantGap.lean), the two absolute values $X,Y$ respectively satisfy $X\le 6m(X-Y)$ for all sufficiently large $m$. The squared imaginary part of a reduced companion period is at most $(m-1)/4$. The exponential gap outgrows the bounded error in the leading term at infinity.

For any fixed exceptional parameter $c$, [local period separation](ZilberPink/CMSeparateInvariant.lean) gives $1/|j(x)-j(c)|\le A_c m^6$ whenever the values differ and $x$ has index $m$. Compare the much stronger uniform estimate of [Bilu, Faye and Zhu](https://arxiv.org/abs/1903.07126). In particular, [Lean proves finiteness](ZilberPink/CMReciprocal.lean) for $(j(x)-j(a))(j(y)-j(b))=c$ with fixed exceptional $a,b$, any nonzero complex $c$, and both $x,y$ exceptional. Existence of such a pair would make $c$ algebraic.

## Two equations at infinity

Suppose $P(j(x),j(y))=Q(j(y),j(x))=0$ with complex coefficients. View each polynomial as a polynomial in its first argument with coefficients in the second. For **each** polynomial require the following.

1. It is nonzero. The degree in the second argument of every coefficient is at most that of the leading coefficient.
2. Every root of the leading coefficient is a CM j-value.
3. At each such root, specialization in the second argument leaves a nonzero polynomial.

The [first two conditions](ZilberPink/CMAtInfinity.lean) allow a polynomial upper bound in the companion index wherever the leading coefficient does not vanish. The [third condition](ZilberPink/CMBadFibers.lean) gives only finitely many remaining pairs. Although the polynomials may have transcendental coefficients, [finite sets of algebraic witnesses](ZilberPink/CMTwistMatch.lean) suffice to match conjugates of the equations on the exceptional pairs and on the leading roots. This gives uniform bounds over the orbit. [Simultaneous exceptional pairs are finite](ZilberPink/CMBoundaryCurve.lean). Every regular family in the period square satisfying both equations has [finite optima and the pullback Zilber–Pink conclusion](ZilberPink/PeriodSquareJConclusion.lean). For a single curve one can try using its equation in both variable orders. The conditions exclude many curves.

## A rational curve with exactly two numerical exceptions

Take the Legendre parameters $x$ and $y=F(x)=(2x-1)/(x+1)$ on the complex line with $0,1,-1,1/2,2$ deleted. [`Reciprocal.curve`](ZilberPink/LegendreReciprocalCurve.lean) is their closed irreducible graph in the twice-punctured square. It is defined over the algebraic numbers. The rank-four variation `Reciprocal.system` is the direct sum of the two weight-one Legendre systems.

[`Reciprocal.ranks`](ZilberPink/LegendreReciprocalLoops.lean) gives period dimension one, generic orbit dimension two and monodromy dimension six. A loop about zero acts by a nontrivial unipotent matrix in the first summand alone. Reparametrization by the [inverse transformation](ZilberPink/LegendreReciprocalParameter.lean) gives a loop about $1/2$ acting in the second summand alone. The moving adjoint has rank six and full monodromy Lie algebra.

[`Reciprocal.numerical_iff`](ZilberPink/LegendreReciprocalLocus.lean) identifies the numerical subvarieties as point singletons where both parameters are exceptional. [Both roots of $x^2-x+1=0$](ZilberPink/LegendreReciprocalPoints.lean) give such points. At either root, $F(x)=x$ and $x/(x-1)=1-x$. The middle period therefore satisfies $-1/\tau=\tau\pm1$. Both roots have $j=0$.

The [identity](ZilberPink/LegendreReciprocalIdentity.lean)

$$
\big(j(x)-1728\big)\big(j(F(x))-1728\big)=1728^2
$$

places every simultaneous exception in the finite set given by [`finite_reciprocal`](ZilberPink/CMReciprocal.lean). [`Reciprocal.arithmetic_curve`](ZilberPink/LegendreReciprocalFinite.lean) gives both finiteness and two distinct examples. The [exact classification](#exact-solutions-on-the-reciprocal-curve) below proves they exhaust the numerical locus. The same module gives finite optima on the curve, for regular maps into the graph and on all closed inputs of the parameter line. `Reciprocal.pullbackZilberPink` gives the finite-union conclusion on every smooth regular pullback at its arithmetic levels. On the original line, [`Reciprocal.finite_combined`](ZilberPink/LegendreReciprocalCombined.lean) gives finiteness of both the combined family and its point locus at every domain level containing monodromy. The numerical classification alone does not classify any additional exceptions from the quotient singularity test.

The [Euler system](ZilberPink/LegendreReciprocalEuler.lean) of the second parameter has simple poles at $1/2,2,-1$. The residue at $-1$ is minus the sum of the other two. The resulting [moving system](ZilberPink/LegendreReciprocalMoving.lean) has logarithmic ends, coefficients equivariant over the algebraic numbers and a constant Lie bracket and filtration in its de Rham frame. Explicit arithmetic patches are available for the [pair](ZilberPink/LegendreReciprocalPairPatch.lean) and its [moving adjoint](ZilberPink/LegendreReciprocalPatch.lean). [`Reciprocal.point_tests` and `Reciprocal.moving_tests`](ZilberPink/LegendreReciprocalTests.lean) give `HasPointJetBounds`, `NumericalHeightBound` and `NumericalBoundaryComparison` by applying the [curve criterion](ZilberPink/CurveJetCriterion.lean) to the finite set of algebraic numerical points. These estimates follow from finiteness in this example. They provide no uniform estimate for varying arithmetic curves.

### Exact solutions on the reciprocal curve

For exceptional Legendre parameters $x,y$ the equation

$$
(j(x)-1728)(j(y)-1728)=1728^2
$$

holds exactly when $x^2-x+1=y^2-y+1=0$. [The two implications](ZilberPink/CMExplicitReciprocal.lean) allow the discriminants to differ. On the graph $y=(2x-1)/(x+1)$ the two roots are fixed points. Hence the [numerical class and its locus](ZilberPink/CMExplicitLocus.lean) consist exactly of the two points with parameter $(1\pm i\sqrt3)/2$. This identifies the numerical part of the atypical class. It leaves the singular-image condition at an arbitrary chosen level to the separate finite-union theorem.

Choose the largest index $m$ among the algebraic conjugates of both coordinates and conjugate again to make one j-value principal. The other index $n$ is still at most $m$. For $m\ge7$, the [discriminant quotient formula](ZilberPink/CMExplicitInvariant.lean), [Euler product estimate](ZilberPink/CMExplicitProduct.lean) and [Schwarz lemma on the cut plane](ZilberPink/CMExplicitDisk.lean) give a [period $z$ for the second value](ZilberPink/CMExplicitPartner.lean) satisfying

$$
r=\left|\frac{z-i}{z+i}\right|
   \le \frac{250}{19}\exp(-\pi\sqrt m/2).
$$

Equality of j-values preserves the integral modular orbit, so $z$ satisfies an integral quadratic equation $az^2+bz+c=0$ of discriminant $-n$. The [disk radius identity](ZilberPink/CMExplicitCayley.lean) gives

$$
((a-c)^2+b^2)(1-r^2)^2=4r^2 n .
$$

The integer factor is positive since the reciprocal equation excludes $z=i$. The [numerical bounds](ZilberPink/CMExplicitNome.lean) give a [contradiction](ZilberPink/CMExplicitSeparation.lean), including the borderline index seven. [The small indices](ZilberPink/CMExplicitSmall.lean) have principal j-values zero and 1728. [Only zero can occur](ZilberPink/CMExplicitPrincipal.lean), which forces the other j-value to vanish as well.

## The shifted Legendre pair

For the two parameters $x$ and $y=x-1$, the punctures at $x=1$ and infinity are common to both. In the [partial fractions of their j-values](ZilberPink/LegendreShiftFraction.lean), the second-order terms at both common punctures cancel upon subtraction. At the other two punctures, the companion parameter takes the exceptional value $-1$ or $2$. Together with [bounds on the parameter and its reciprocal](ZilberPink/LegendreShiftNorm.lean), separation from these two exceptional values gives [the estimate](ZilberPink/LegendreShiftBound.lean)

$$
|j(x)-j(y)|^2\le C\bigl(m^4+|j(x)|+|j(y)|\bigr)
$$

when both parameters are exceptional and both discriminant indices are at most $m$. The constant is independent of the pair and of $m$.

The [comparison over joint conjugates](ZilberPink/CMCloseOrbit.lean) handles distinct j-values. Equal j-values satisfy a nonzero polynomial equation in $x$. Together these give [finiteness of all simultaneous exceptional parameters](ZilberPink/CMShifted.lean). The [shifted-pair applications](ZilberPink/LegendreShiftPair.lean) give the point estimates for the rank-four system and its moving variation, finite optima for every closed input, the finite-union conclusion at each allowed domain level, and finite optima for pullbacks of the period square constrained by the equation $y=x-1$. This argument does not enumerate the simultaneous points.
