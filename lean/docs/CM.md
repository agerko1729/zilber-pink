# Complex multiplication in the Legendre family

[André–Oort in every finite power](ANDRE-OORT.md) · [Bounded Weil height](COMPACT-COUNTS.md#bounded-weil-height-on-complex-bases)

[Proofs by topic](README.md) · [Exact statement and open problems](../THEOREM.md)

**In this guide**

- Lean proves the analytic Zilber–Pink conclusion for [direct sums of two polarized integral elliptic variations](#arbitrary-integral-elliptic-variations), including [all regular pullbacks from the Legendre square](#finiteness-on-the-legendre-square).
- The [shifted pair](#the-shifted-legendre-pair) and [fractional linear pair](#a-rational-curve-with-exactly-two-numerical-exceptions) have explicit exceptional loci.
- For curves in arbitrary modular powers, [two tests on three and four coordinates](#curves-in-arbitrary-powers-and-the-test-on-four-coordinates) are still unproved in general in Lean. See [the classical triple results and the scope of the Lean criteria](DENOMINATORS.md#prior-results-and-limits-of-the-proof). [Explicit families of arithmetic curves](#arithmetic-curves-in-all-modular-powers) satisfy both tests.

[Further finiteness theorems](MODULAR.md) treat special members with up to two constant coordinates in any codimension and simultaneous CM tuples under explicit boundary conditions.

[Two full period images](#two-ordered-modular-period-images) give an example where the singular-image clause accounts for every atypical point. The computations here use the full ordered modular level.

[Examples and their Hodge loci](EXAMPLES.md) · [Conjecture and scope](../SCOPE.md) · [Axiom audit](../Audit.lean)

The arithmetic step is the classical theorem of [André on pairs of singular moduli](https://doi.org/10.1515/crll.1998.505.203). For effective results and the use of conjugates near the cusp and Diophantine estimates, see [Kühne](https://annals.math.princeton.edu/2012/176-1/p13) and [Bilu, Masser and Zannier](https://doi.org/10.1017/S0305004112000461). See also [Pila’s theorem for arbitrary powers](https://annals.math.princeton.edu/2011/173-3/p11). The Lean proof of the square constructs its own estimates. It gives no computable threshold for all curves or general theorem for arbitrary variations.

## Elliptic periods and integral modular values

Throughout this discussion $x\ne 0,1$ is the Legendre parameter. The period in the middle chart is $\tau(x)=i K(1-x)/K(x)$. Here the argument of $K$ is the square of the modulus. The other two charts first replace $x$ by $x/(x-1)$ and by $(1-x)/(-x)$, respectively. The set [`exceptional`](../ZilberPink/LegendreExceptions.lean) consists of parameters whose chosen period satisfies a monic rational quadratic equation. All the chosen periods lie in the upper half-plane.

Write $q=e^{\pi i\tau}$ and $U(t)=\prod_{n\ge 1}(1-t^n)^{24}$, so that $\Delta(\tau)=q^2 U(q^2)$. [`Delta.unit_asymptotic`](../ZilberPink/LegendreDeltaProduct.lean) shows that truncating $U$ after $N$ factors gives error $o(t^N)$ at zero for every $N$. For the period of the middle chart, [`Delta.h_tau`](../ZilberPink/LegendreDeltaIdentity.lean) proves

$$
4096\,\frac{\Delta(2\tau(x))}{\Delta(\tau(x))}=\frac{16x^2}{1-x}.
$$

The proof glues the discriminant quotient across the three charts. The nome extends across zero with positive vanishing order $m$. Dividing the glued function by $(x^2/(1-x))^m$ gives an entire function, bounded at infinity by symmetry. It is constant. Differentiating the product identity at zero gives $m=1$ and leading nome coefficient $1/16$.

In all three charts [`Delta.J_patch`](../ZilberPink/LegendreDeltaInvariant.lean) identifies [`Delta.J`](../ZilberPink/CMInvariant.lean) plus 768 with

$$
j(x)=256\,\frac{(1-x+x^2)^3}{x^2(1-x)^2}.
$$

For classical conventions on the nome, the elliptic integrals and the modular functions, see [NIST DLMF §23.15](https://dlmf.nist.gov/23.15). The symbol `Delta.J` in Lean denotes the shifted invariant.

[`Modular.homeomorph`](../ZilberPink/LegendreModularInvariant.lean) identifies the topological quotient of the upper half-plane by $\mathrm{SL}_2(\mathbb Z)$ with $\mathbb C$ via `Delta.J` plus 768. The [rational j-function](../ZilberPink/LegendreModularFiber.lean) is open and onto, and the six puncture permutations account for all parameters in a fiber. These parameters give the same period class, yielding a continuous section. Its image is closed by Hausdorffness and open because the period derivative never vanishes. Connectedness gives surjectivity. Consequently [`Delta.J_eq_iff`, `Delta.exists_period` and `exceptional_iff_singular_modulus`](../ZilberPink/LegendreModularOrbits.lean) give orbit separation, realization of every period modulo integral transformations and the exact imaginary-quadratic criterion.

[`exceptional_integral_j`](../ZilberPink/LegendreDeltaIntegral.lean) uses [`Delta.integral_J`](../ZilberPink/CMIntegral.lean). Compare [Zagier, *Elliptic Modular Forms and Their Applications*, Proposition 24 and its corollary](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=69). The [monic equation](../ZilberPink/LegendreDeltaDenominator.lean) for $t=16x$ is

$$
(t^2-16t+256)^3-j(x)t^2(16-t)^2=0.
$$

For every exceptional $x$, the numbers $16x,16/x,16/(1-x)$ are algebraic integers. The rational exceptional parameters are exactly $-1,1/2,2$.

## Arithmetic graphs in the elliptic square

Consider $y=ax+b$ with $a\ne0$ and both parameters different from 0 and 1. [`AffineGraph.curve`](../ZilberPink/LegendreDeltaLines.lean) is the closed irreducible graph in the punctured square. Either of the following [obstructions](../ZilberPink/LegendreDeltaObstruction.lean) excludes simultaneous exceptional parameters.

* $a$ is an algebraic integer and $16b$ is not.
* $b=0$ and at least one of $256a,256/a$ is not an algebraic integer.

The first condition uses $16y-a(16x)=16b$. The second uses $(16y)(16/x)=256a$ and $(16x)(16/y)=256/a$. Examples are $y=x+1/3$ and $y=3x$.

For algebraic $a,b$ satisfying either condition, [`AffineGraph.arithmetic_curve`](../ZilberPink/LegendreDeltaExamples.lean) gives a curve defined over the algebraic numbers, of source and period dimension one and generic orbit dimension two. The graph itself is its only optimum. The numerical locus of the rank-four system on the parameter line is empty. The combined sheaf criterion has the finite-union conclusion at every domain level containing monodromy. Every regular pullback to a smooth model has this conclusion at its own arithmetic levels. The obstruction does not decide finiteness for all arithmetic curves.

## Large-prime congruences

For every finite set $S$ of complex algebraic integers, [`CM.exists_threshold`](../ZilberPink/CMGaloisThreshold.lean) gives a bound $B$ depending on $S$. If $x,y\in S$, $p>B$ is prime and $((x^p-y)(x-y^p))^n/p$ is integral for some $n\ge0$, a field automorphism of $\mathbb C$ takes $x$ to $y$. Indeed, [reduction in characteristic $p$](../ZilberPink/CMGaloisReduction.lean) identifies one of the residues with the $p$-th power of the other. Every integral polynomial vanishing on the first then vanishes on the second modulo that prime. A nonzero value of the first minimal polynomial at the second survives all sufficiently large primes, by clearing the denominator of its inverse. The resulting [conjugacy](../ZilberPink/CMGaloisRoot.lean) extends from the algebraic numbers to the complex field. The theorem gives no numerical value for the threshold.

[Integrality of imaginary quadratic values](../ZilberPink/CMIntegral.lean) uses an integral matrix of nonsquare determinant fixing the period. The product of the differences of the invariant and its transforms over the triangular representatives vanishes there. Unequal pole orders within each difference give an invertible leading coefficient. [Successive subtraction of powers of the invariant](../ZilberPink/CMGenerator.lean) produces a polynomial over the algebraic integers. Dividing by the leading coefficient gives a monic equation.

For odd prime $p$, let $X=J(z)$ and $Y=J(pz)$, where $z$ lies in the upper half-plane and both values are integral. [Lean proves the displayed divisibility](../ZilberPink/CMMixedCongruence.lean) for the number $n$ of triangular representatives of determinant $p$. Compare [Cox, §11, Theorem 11.18](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=246) on Kronecker's congruence. Here Frobenius on the expansions at infinity makes one of the two differences divisible by $p$ on each sheet. Passing to an invariant product and subtracting its principal part gives the specialized assertion. No irreducibility or integral modular polynomial theorem is imported.

At fixed discriminant $-m$, reduction gives only finitely many modular values, including the values obtained from imprimitive quadratic equations. Starting with a primitive equation, [two changes of variables and prime steps](../ZilberPink/CMClassPrincipal.lean) reach the principal period $((m\bmod 2)+i\sqrt m)/2$ using only primes above the threshold. Thus [values from primitive equations of the same discriminant are conjugate](../ZilberPink/CMConjugacy.lean).

## Bounding a joint Galois orbit

The [index](../ZilberPink/CMParameterIndex.lean) is the least positive absolute discriminant of a primitive equation for a chosen period at an exceptional parameter. There are finitely many parameters up to any index bound. The largest index $m$ in the union of the two coordinate orbits occurs at a conjugate of one coordinate. A further automorphism takes its modular value to the principal value at $m$. The other coordinate still has index at most $m$. [This argument](../ZilberPink/CMOrbitBounds.lean) avoids assuming that an automorphism preserves the index. A [separate proof of invariance](../ZilberPink/CMIndexGalois.lean) uses the full determinant correspondences.

The [principal absolute j-value](../ZilberPink/CMDominantGrowth.lean) grows faster than any power of $m$. For a [different value of index at most $m$](../ZilberPink/CMDominantGap.lean), the two absolute values $X,Y$ respectively satisfy $X\le 6m(X-Y)$ for all sufficiently large $m$. The squared imaginary part of a reduced companion period is at most $(m-1)/4$. The exponential gap outgrows the bounded error in the leading term at infinity.

For any fixed exceptional parameter $c$, [local period separation](../ZilberPink/CMSeparateInvariant.lean) gives $1/|j(x)-j(c)|\le A_c m^6$ whenever the values differ and $x$ has index $m$. Compare the much stronger uniform estimate of [Bilu, Faye and Zhu](https://arxiv.org/abs/1903.07126). In particular, [Lean proves finiteness](../ZilberPink/CMReciprocal.lean) for $(j(x)-j(a))(j(y)-j(b))=c$ with fixed exceptional $a,b$, any nonzero complex $c$, and both $x,y$ exceptional. Existence of such a pair would make $c$ algebraic.

## Two equations at infinity

Suppose $P(j(x),j(y))=Q(j(y),j(x))=0$ with complex coefficients. View each polynomial as a polynomial in its first argument with coefficients in the second. For **each** polynomial require the following.

1. It is nonzero. The degree in the second argument of every coefficient is at most that of the leading coefficient.
2. Every root of the leading coefficient is a CM j-value.
3. At each such root, specialization in the second argument leaves a nonzero polynomial.

The [first two conditions](../ZilberPink/CMAtInfinity.lean) allow a polynomial upper bound in the companion index wherever the leading coefficient does not vanish. The [third condition](../ZilberPink/CMBadFibers.lean) gives only finitely many remaining pairs. Although the polynomials may have transcendental coefficients, [finite sets of algebraic witnesses](../ZilberPink/CMTwistMatch.lean) suffice to match conjugates of the equations on the exceptional pairs and on the leading roots. This gives uniform bounds over the orbit. [Simultaneous exceptional pairs are finite](../ZilberPink/CMBoundaryCurve.lean). Every regular family in the period square satisfying both equations has [finite optima and the pullback Zilber–Pink conclusion](../ZilberPink/PeriodSquareJConclusion.lean). For a single curve one can try using its equation in both variable orders. The conditions exclude many curves.

## A rational curve with exactly two numerical exceptions

Take the Legendre parameters $x$ and $y=F(x)=(2x-1)/(x+1)$ on the complex line with $0,1,-1,1/2,2$ deleted. [`Reciprocal.curve`](../ZilberPink/LegendreReciprocalCurve.lean) is their closed irreducible graph in the twice-punctured square. It is defined over the algebraic numbers. The rank-four variation `Reciprocal.system` is the direct sum of the two weight-one Legendre systems.

[`Reciprocal.ranks`](../ZilberPink/LegendreReciprocalLoops.lean) gives period dimension one, generic orbit dimension two and monodromy dimension six. A loop about zero acts by a nontrivial unipotent matrix in the first summand alone. Reparametrization by the [inverse transformation](../ZilberPink/LegendreReciprocalParameter.lean) gives a loop about $1/2$ acting in the second summand alone. The moving adjoint has rank six and full monodromy Lie algebra.

[`Reciprocal.numerical_iff`](../ZilberPink/LegendreReciprocalLocus.lean) identifies the numerical subvarieties as point singletons where both parameters are exceptional. [Both roots of $x^2-x+1=0$](../ZilberPink/LegendreReciprocalPoints.lean) give such points. At either root, $F(x)=x$ and $x/(x-1)=1-x$. The middle period therefore satisfies $-1/\tau=\tau\pm1$. Both roots have $j=0$.

The [identity](../ZilberPink/LegendreReciprocalIdentity.lean)

$$
\big(j(x)-1728\big)\big(j(F(x))-1728\big)=1728^2
$$

places every simultaneous exception in the finite set given by [`finite_reciprocal`](../ZilberPink/CMReciprocal.lean). [`Reciprocal.arithmetic_curve`](../ZilberPink/LegendreReciprocalFinite.lean) gives both finiteness and two distinct examples. The [exact classification](#exact-solutions-on-the-reciprocal-curve) below proves they exhaust the numerical locus. The same module gives finite optima on the curve, for regular maps into the graph and on all closed inputs of the parameter line. `Reciprocal.pullbackZilberPink` gives the finite-union conclusion on every smooth regular pullback at its arithmetic levels. On the original line, [`Reciprocal.finite_combined`](../ZilberPink/LegendreReciprocalCombined.lean) gives finiteness of both the combined family and its point locus at every domain level containing monodromy. The numerical classification alone does not classify any additional exceptions from the quotient singularity test.

The [Euler system](../ZilberPink/LegendreReciprocalEuler.lean) of the second parameter has simple poles at $1/2,2,-1$. The residue at $-1$ is minus the sum of the other two. The resulting [moving system](../ZilberPink/LegendreReciprocalMoving.lean) has logarithmic ends, coefficients equivariant over the algebraic numbers and a constant Lie bracket and filtration in its de Rham frame. Explicit arithmetic patches are available for the [pair](../ZilberPink/LegendreReciprocalPairPatch.lean) and its [moving adjoint](../ZilberPink/LegendreReciprocalPatch.lean). [`Reciprocal.point_tests` and `Reciprocal.moving_tests`](../ZilberPink/LegendreReciprocalTests.lean) give `HasPointJetBounds`, `NumericalHeightBound` and `NumericalBoundaryComparison` by applying the [curve criterion](../ZilberPink/CurveJetCriterion.lean) to the finite set of algebraic numerical points. These estimates follow from finiteness in this example. They provide no uniform estimate for varying arithmetic curves.

### Exact solutions on the reciprocal curve

For exceptional Legendre parameters $x,y$ the equation

$$
(j(x)-1728)(j(y)-1728)=1728^2
$$

holds exactly when $x^2-x+1=y^2-y+1=0$. [The two implications](../ZilberPink/CMExplicitReciprocal.lean) allow the discriminants to differ. On the graph $y=(2x-1)/(x+1)$ the two roots are fixed points. Hence the [numerical class and its locus](../ZilberPink/CMExplicitLocus.lean) consist exactly of the two points with parameter $(1\pm i\sqrt3)/2$. This identifies the numerical part of the atypical class. It leaves the singular-image condition at an arbitrary chosen level to the separate finite-union theorem.

Choose the largest index $m$ among the algebraic conjugates of both coordinates and conjugate again to make one j-value principal. The other index $n$ is still at most $m$. For $m\ge7$, the [discriminant quotient formula](../ZilberPink/CMExplicitInvariant.lean), [Euler product estimate](../ZilberPink/CMExplicitProduct.lean) and [Schwarz lemma on the cut plane](../ZilberPink/CMExplicitDisk.lean) give a [period $z$ for the second value](../ZilberPink/CMExplicitPartner.lean) satisfying

$$
r=\left|\frac{z-i}{z+i}\right|
   \le \frac{250}{19}\exp(-\pi\sqrt m/2).
$$

Equality of j-values preserves the integral modular orbit, so $z$ satisfies an integral quadratic equation $az^2+bz+c=0$ of discriminant $-n$. The [disk radius identity](../ZilberPink/CMExplicitCayley.lean) gives

$$
((a-c)^2+b^2)(1-r^2)^2=4r^2 n .
$$

The integer factor is positive since the reciprocal equation excludes $z=i$. The [numerical bounds](../ZilberPink/CMExplicitNome.lean) give a [contradiction](../ZilberPink/CMExplicitSeparation.lean), including the borderline index seven. [The small indices](../ZilberPink/CMExplicitSmall.lean) have principal j-values zero and 1728. [Only zero can occur](../ZilberPink/CMExplicitPrincipal.lean), which forces the other j-value to vanish as well.

## The shifted Legendre pair

For the two parameters $x$ and $y=x-1$, the punctures at $x=1$ and infinity are common to both. In the [partial fractions of their j-values](../ZilberPink/LegendreShiftFraction.lean), the second-order terms at both common punctures cancel upon subtraction. At the other two punctures, the companion parameter takes the exceptional value $-1$ or $2$. Together with [bounds on the parameter and its reciprocal](../ZilberPink/LegendreShiftNorm.lean), separation from these two exceptional values gives [the estimate](../ZilberPink/LegendreShiftBound.lean)

$$
|j(x)-j(y)|^2\le C\bigl(m^4+|j(x)|+|j(y)|\bigr)
$$

when both parameters are exceptional and both discriminant indices are at most $m$. The constant is independent of the pair and of $m$.

The [comparison over joint conjugates](../ZilberPink/CMCloseOrbit.lean) handles distinct j-values. Equal j-values satisfy a nonzero polynomial equation in $x$. Together these give [finiteness of all simultaneous exceptional parameters](../ZilberPink/CMShifted.lean). The [shifted-pair applications](../ZilberPink/LegendreShiftPair.lean) give the point estimates for the rank-four system and its moving variation, finite optima for every closed input, the finite-union conclusion at each allowed domain level, and finite optima for pullbacks of the period square constrained by the equation $y=x-1$. The explicit refinement below rules out every simultaneous point.

### Exact exclusion for the shifted pair

[No exceptional Legendre parameter $x$ has $-x$ or $x-1$ exceptional](../ZilberPink/CMShiftExactLocus.lean). Since $j(1-x)=j(x)$, the second exclusion follows from the first. The numerical class and its locus on the original shifted pair are empty. This strengthens the partial-fraction finiteness argument for that graph. The additional singular-image condition in the combined atypical class depends on the chosen quotient and is outside this exclusion.

Among the conjugates of both opposite parameters, choose one of maximal discriminant index $m$ and send its j-value to the principal value. Write $u,-u$ for the resulting parameters. The other index $n$ is at most $m$. When $m\ge7$, [factoring the cubic for the discriminant quotient](../ZilberPink/CMShiftExactFactors.lean) shows that one of $u,1-u,1/u$ has [modulus at most $19q$](../ZilberPink/CMShiftExactNome.lean), where $q=\exp(-\pi\sqrt m/2)$ and $mq\le7/62$.

If $u$ is small, the two j-values are distinct. After choosing the sign with nonnegative real part, the [right half-plane coordinates](../ZilberPink/CMShiftExactChart.lean) for a [disk of Legendre parameters](../ZilberPink/CMShiftExactMotion.lean) give period lifts $z,w$ for the two j-values. [Schwarz's lemma](../ZilberPink/CMShiftExactDistance.lean) bounds $|z-w|/|z-\bar w|$ by $0.45|u|$, even after the same modular substitution on both periods. Make the first period principal. The resulting distance is strictly less than $1/m$. An [integral quadratic form calculation](../ZilberPink/CMShiftExactGap.lean) forces the second period to coincide with the first, a contradiction. Inversion of both parameters reduces a small $1/u$ to [this same case](../ZilberPink/CMShiftExactShared.lean).

If $1-u$ is small, a [period for the opposite parameter](../ZilberPink/CMShiftExactOther.lean) violates the separation bound at $i$. For $m<7$, the only possible j-values are zero and 1728. [Their parameter fibers](../ZilberPink/CMShiftExactPrincipal.lean) contain no opposite pair.

## The discriminant index and determinant correspondences

For two Legendre parameters, the existence of an [integral matrix matching chosen patch periods](../ZilberPink/CMIndexDeterminant.lean) at a given positive determinant is [preserved after simultaneous conjugation](../ZilberPink/CMIndexMarking.lean), in arbitrary patches containing the new parameters. The statement fixes the determinant. It does not require the matrix or its entries to remain unchanged.

[The multiset of modular values at determinant $N$](../ZilberPink/CMHeckeValues.lean) includes imprimitive matrices, with one entry per left $\mathrm{SL}_2(\mathbb Z)$-orbit. For every positive $N$, if $z,w$ are in the upper half-plane and a field automorphism $\sigma$ sends $J(z)$ to $J(w)$, it sends this entire multiset at $z$ to the one at $w$. Here $J$ is normalized so that $J+768$ is the classical j-invariant. In particular the determinant-$N$ correspondence on classical j-values is invariant under simultaneous application of $\sigma$.

The proof uses [pairs of expansions](../ZilberPink/CMHeckeJets.lean). Their coefficients are related by $\sigma$, with limits taken separately on each side. No continuity of $\sigma$ is used. Conjugating roots of unity [permutes the triangular representatives](../ZilberPink/CMHeckePermutation.lean) and gives [matching Laurent expansions](../ZilberPink/CMHeckeSheets.lean). Subtraction of the [principal parts](../ZilberPink/CMHeckeModular.lean) gives equality for the [modular products](../ZilberPink/CMHeckeProduct.lean) at corresponding arguments and arbitrary complex test values. Polynomial roots recover the multiplicities.

After [removing scalar orbits](../ZilberPink/CMIndexScalar.lean), a [diagonal occurrence](../ZilberPink/CMIndexReturns.lean) is still an invariant test. For a principal period of discriminant $-m$, write its equation as $z^2=pz-k$, with $p\in\{0,1\}$ and $4k=m+p$. The determinant of a nonscalar fixing matrix is then [of the form](../ZilberPink/CMIndexNorm.lean) $d^2+pde+ke^2$ with $e\ne0$. For $k>1$, the [first occurrence](../ZilberPink/CMIndexFirst.lean) is at $N=k$, and $N=k+1$ occurs precisely when $p=0$. Those tests recover $m$. The two smaller discriminants have distinct rational principal j-values.

Together with [conjugacy to a principal value](../ZilberPink/CMConjugacy.lean), this proves [Galois invariance of the discriminant index](../ZilberPink/CMIndexGalois.lean). Two exceptional parameters have equal index exactly when their j-values are conjugate. The result concerns conjugacy of j-values. It does not assert transitivity on the Legendre parameters above those values. [Primitive period equations](../ZilberPink/CMIndexPeriods.lean) transfer at conjugate modular values. The [integral minimal polynomial of a singular modulus](../ZilberPink/CMIndexClasses.lean) has precisely the classical j-values of the same primitive discriminant as its complex roots. Its degree over $\mathbb Q$ is the number of distinct such values. No lower bound for this degree is asserted.

## Discriminants and Hodge heights

For a Legendre parameter in a number field, `parameterCost` is the field degree times one plus the absolute logarithmic height. The primitive discriminant has absolute value at most a universal constant times the square of this cost. Indeed, an embedding realizes the principal modular value, whose logarithmic size grows at least as the square root of the discriminant up to an additive constant. The height of the rational function giving the invariant controls that size under every embedding. The result applies in the field generated by the parameter. It gives no power lower bound in the field degree alone.

On an irreducible model stable over the algebraic numbers, the chart cost of an arithmetic singleton controls, polynomially, a common field degree and the absolute logarithmic heights of all its normalized coordinates. At a singleton the system of low equations has no free coordinates. The relative lifting estimates then apply to the point itself. A scalar graph defined over the algebraic numbers also gives polynomial control of its value, by specializing a finite system of equations. For one elliptic system on a smooth model these estimates bound the intrinsic height at every arithmetic point. At a non-CM parameter the height agrees with the generic height.

For simultaneous CM points in a finite tuple, reduce the elliptic markings individually by integral isometries. After multiplying the joint Hodge circle grading by a common positive integer, every entry squares to an integer. To obtain integral directions inside the joint Lie algebra, split the support whenever a field automorphism acts by different signs on different entries. When every action has a common sign, multiplying by a nonzero entry gives rational algebraic integers. The resulting integral matrices span a space containing the grading. This suffices for the Hodge tensor equations and the polynomial bound on the intrinsic height, including when CM fields or parameters repeat. The exponent can depend on the fixed tuple. The same result holds for external powers of the elliptic line and square with any stable parameter model.

On **every Zariski-closed input of the Legendre square**, the arithmetic optima satisfy `OptimalHeightBound`. Take the Zariski closure of the union of all arithmetic subvarieties of the input. Its finitely many components are arithmetic, and any optimum strictly inside one of them has an orbit dimension drop of at least two. On this square such an optimum is a simultaneous CM point. The exponent for the components can depend on the input. This is a polynomial estimate in the chart cost. It yields neither a uniform absolute bound nor finiteness by itself. In higher powers, a drop can also arise from relations among non-CM periods.

## The Legendre family at the full modular level

For the weight-one [Legendre variation](../ZilberPink/LegendrePeriod.lean) on $\mathbb C\setminus\{0,1\}$, [`usualFactor z`](../ZilberPink/BBTLegendreFactor.lean) constructs an algebraic period factorization for **every choice of reference point** $z$. The chosen group is the full group of integral isometries of the alternating form, [exactly the changes of marking from $\mathrm{SL}_2(\mathbb Z)$](../ZilberPink/BBTLegendreGroup.lean). It [contains monodromy and satisfies `ArithmeticLevel`](../ZilberPink/BBTLegendreLevel.lean). The first map is the [surjective regular map to the whole affine line](../ZilberPink/BBTLegendreTarget.lean)

$$
x\longmapsto j(x)=256(1-x+x^2)^3/(x^2(1-x)^2).

$$
The second is a [homeomorphism onto the domain quotient](../ZilberPink/BBTLegendreParameter.lean). [`analytic_extensions`](../ZilberPink/BBTLegendreCharts.lean) proves both local holomorphic extension equations in an arbitrary quotient embedding chart. In particular the factorization works at the elliptic branch values $0$ and $1728$.

A [polarized filtration frame](../ZilberPink/BBTLegendreSlope.lean) gives a slope in the upper half-plane. The [real identity orbit of complex dimension one](../ZilberPink/BBTLegendreDomain.lean) contains all such flags. The modular function $\Delta.J+768$ in the library’s normalization [separates the integral orbits](../ZilberPink/BBTLegendreClasses.lean) and [agrees with the rational $j$-function after any path transport](../ZilberPink/BBTLegendrePeriod.lean). The inverse preserves holomorphic germs by [descent through a locally open analytic map of curves](../ZilberPink/BBTLegendreDescent.lean). This uses the analytic inverse function theorem off isolated critical points and the removable singularity theorem at the center.

[`usualPeriodIso`](../ZilberPink/BBTLegendreFactor.lean) identifies the reduced locally ringed spaces for each irreducible image closure. The algebraic atypical family is [empty when the target is smooth and its dimension equals the generic domain dimension](../ZilberPink/BBTLegendreFull.lean). Both dimensions are one here. This constructs one positive-dimensional instance of the [algebraic model requirement](../ZilberPink/AlgebraicZilberPink.lean). It makes no assertion about existence at arbitrary levels.

## Isogeny degrees and Hodge heights in Legendre powers

Start with the [field comparison](../ZilberPink/IsogenyHeightField.lean) and the [height witnesses](../ZilberPink/IsogenyHeightWitnesses.lean). All the theorem names in this section lie in `ZilberPink.Legendre.IsogenyHeight`. The index `matchIndex x y` is the least positive integral determinant of a projective match between the two periods. It is zero if no match exists. For parameters outside $\{0,1\}$, `periodMatch_iff_correspondence` and `matchIndex_le_iff` justify this interpretation in any two valid patch markings. The definition uses a Hecke correspondence on the two $j$-values, and `matchIndex_map` proves invariance under every field automorphism of $\mathbb C$.

**CM and bounded matches.** `matchIndex_discriminants` bounds the index polynomially in an upper bound on the two primitive CM discriminants. `matchIndex_CM` gives a polynomial arithmetic bound when the first parameter is exceptional. `Presentation.height_bounded_matches` bounds the joint intrinsic height of arithmetic points in any fixed elliptic presentation with controlled parameter costs and a fixed upper bound on determinants of its non-CM matches. In particular `standard_power_separate` and `square_power_separate` allow arbitrary CM entries, repeated non-CM $j$-values and unrelated non-CM periods in every fixed power over a stable parameter model. `costs_of_graphs` handles arithmetic parameter graphs.

**Polynomial bound.** [`fieldEstimate`](../ZilberPink/Elliptic/Estimate.lean) bounds the index by $C([K:\mathbb Q]\,(2+h(x)+h(y)))^n$ for every number field $K$, embedding into $\mathbb C$ and admissible pair in $K$. Here $h$ denotes absolute logarithmic height. The constants $C,n$ are absolute and unspecified. The [proof guide](ELLIPTIC.md) explains the elliptic period argument. `determinantBound_iff_fieldEstimate` identifies the estimate with the bound for related non-CM pairs under the degree and height budgets of `ArithmeticCost`. Each of the following is equivalent to the estimate and therefore holds.

- Polynomial intrinsic point heights everywhere on the square, or just where the point orbit rank is at most one (`determinantBound_iff_square`, `determinantBound_iff_square_drop`).
- Polynomial point heights on orbit drops of at least two in every ordinary power of the line, or just on the third power (`determinantBound_iff_powers`, `determinantBound_iff_cube_drop`).
- The dyadic marking comparison on those point drops of the third power at any fixed reference point (`fieldEstimate_iff_comparison`).

For the forward implication, isolate the traceless Lie directions of each non-CM period class. Put each integral correspondence from a reference factor in Hermite normal form. Three elementary matrices then give bounded rational projections for the directions spanning that class. After removing these directions from the grading, only the quadratic-period projections remain. Their entries have bounded denominators and integral squares after scaling. This puts the entire grading in the span of small integral Lie elements and gives `Presentation.intrinsicHeight`. At any maximal point the estimate controls the height of the subvariety. No independence assumption on CM fields is needed.

For the converse, the cusp pole of the modular invariant bounds the imaginary part in a reduced marking by the log size of the invariant. The explicit Weil form gives coordinate bounds from intrinsic lengths. A bounded detecting line yields an integral Lie basis. Four-variable linear equations for a nonzero intertwiner then give an integral match of bounded positive determinant. Repeating the first parameter gives a triple with orbit rank at most one, so the point drop is at least two.

**Remaining conditions.** `determinantBound.bits` gives the subpower bound on the bit length of the match index used in `standard_power_witnesses` and `square_power_witnesses`. `DeterminantBits.regularParametersFinite` still requires `HasDropJetPatches` and `MotionEscapeTest` on every arithmetic closed input of every ordinary power of the line. The estimate allows the index to grow with the parameter costs. The code uses period correspondences throughout and does not construct algebraic elliptic-curve isogenies.

## Two ordered modular period images

### The ordered modular square and two period curves

Take the level [$\mathrm{SL}_2(\mathbb Z)\times\mathrm{SL}_2(\mathbb Z)$](../ZilberPink/BBTSquareGroup.lean) acting on the two lattices in their given order. For a pair of Legendre parameters on a smooth irreducible base with generic orbit dimension two, it [contains monodromy and satisfies `ArithmeticLevel`](../ZilberPink/BBTSquareDomain.lean) at every reference point. The quotient of the real identity orbit [has a global analytic chart](../ZilberPink/BBTSquareCharts.lean) onto $\mathbb C^2$. Its coordinates on the base are the [ordered pair of modular invariants](../ZilberPink/BBTSquarePeriod.lean). The inverse preserves holomorphic germs even over elliptic branch values. The proof uses [openness in each variable](../ZilberPink/BBTSquareParameter.lean) and [extension across thin critical values](../ZilberPink/BBTProductDescent.lean).

A [regular value map](../ZilberPink/BBTSquareFactor.lean) gives an algebraic period factor through the affine plane. [Restriction to the reduced Zariski image closure](../ZilberPink/BBTSquareRestriction.lean) gives a dominant factor with the same holomorphic germ tests. The [full Legendre square](../ZilberPink/BBTSquareFull.lean) maps onto the plane and has empty atypical family. The [two curve models](../ZilberPink/BBTSquareModels.lean) map onto their entire algebraic images. They give explicit tests on local rings in any projective chart. The comparisons below use this particular level.

* For $y=(2x-1)/(x+1)$, the image of the five-punctured line is the smooth hyperbola $(j_1-1728)(j_2-1728)=1728^2$. The [singular locus is empty](../ZilberPink/BBTSquareReciprocal.lean). The numerical and combined atypical classes both consist of the two point subvarieties $x=(1\pm i\sqrt3)/2$.
* For $y=x-1$, the [numerical class is empty](../ZilberPink/CMShiftExactLocus.lean). The [whole image](../ZilberPink/BBTSquareQuarticImage.lean) is the [quartic](../ZilberPink/BBTSquareQuartic.lean)

$$
  c^2-(u-5)ce+2e^2=0,\qquad
  u=\frac{j_1+j_2}{512},\quad v=\frac{j_1-j_2}{512},
  \quad c=2u-19,\quad e=v^2-u+5.

$$
  It has [exactly three singular classes](../ZilberPink/BBTSquareShifted.lean), with values $(2048,2048)$ and both orderings of $2432\pm384\sqrt2$. Writing $s=y+1/y$ and $t=s^2-4$ gives $u=t+5+2/t$, $v=s(t-1)/t$. [Off the three points](../ZilberPink/BBTSquareQuarticInverse.lean), $s=vc/(c-e)$. [At each crossing](../ZilberPink/BBTSquareQuarticBranches.lean), two holomorphic branches have linearly independent velocities, which excludes regularity in dimension one.

There are [twelve parameters](../ZilberPink/BBTSquareShiftCount.lean) above the shifted singular values, with [explicit quadratic coordinates](../ZilberPink/BBTSquareShiftCoordinates.lean). Neither elliptic parameter is exceptional at any of them. Indeed the two $j$-values are conjugate, so exceptionality of one would force simultaneous exceptionality. A point there is [special exactly when its two periods are related by a rational invertible fractional linear transformation](../ZilberPink/BBTSquareShiftTest.lean). This holds over $(2048,2048)$ by equality of the modular invariants. The [reduction of a modular correspondence modulo seven](../ZilberPink/NodeHeckeReduction.lean) preserves the condition of reducing to $1728$ for algebraic integers. [Exactly one of the two distinct conjugate values satisfies this condition](../ZilberPink/NodeHeckeExclusion.lean), ruling out rational matching. Thus **the singularity clause contributes exactly four points despite an empty numerical class**. [The complete atypical locus](../ZilberPink/BBTSquareExact.lean) consists of $x=(1\pm\sqrt5)/2$ and $x=(3\pm\sqrt5)/2$. The eight other parameters map to singular values but are not special.

### The elliptic value modulo seven

The two values `2432 ± 384√2` admit **no** positive-determinant Hecke correspondence, and the Legendre periods above them admit no rational match. The obstruction works for every determinant, including multiples of seven.

The general statement concerns any two algebraic-integer values `x,y` linked by an integral matrix of positive determinant `N` acting on the upper half-plane. In any simultaneous reduction of the algebraic integers to a domain of characteristic seven, `x` reduces to `1728` exactly when `y` does. For the two indicated values the product `(x − 1728)(y − 1728)` is `7·28672`, while the sum `(x − 1728) + (y − 1728)` is `7·201 + 1`. Precisely one of them therefore reduces to `1728`.

Here is the modular calculation. The library identifies the classical `j = Delta.J + 768` by proving `j − 1728 = E₆²/Δ`, with Mathlib’s normalized Eisenstein series and modular discriminant. The principal parts agree and the value at `i` fixes the constant. The nonconstant coefficients of `E₆` are multiples of `504`. The product of the discriminants on all determinant-`N` triangular sheets divided by the original discriminant to the sheet count is a modular function whose leading coefficient is an algebraic unit. Its cusp order must be zero since a positive or negative order would force it or its reciprocal to vanish identically. Integral Laurent expansions then give the Hecke product at `1728` congruent modulo seven to a unit times a power of `1728 − j`. Divided differences of this product remain integral after specialization. The adjugate reverses the correspondence.

The proof treats the analytic modular correspondence and the Legendre Hodge structures directly. It does not require a formal comparison with morphisms or special fibers of algebraic elliptic curves.

### Moving period matches on arithmetic subvarieties

In each fixed power of the Legendre line or square, with any fixed smooth parameter model stable over the algebraic numbers, every special subvariety has intrinsic height at most $(2+\operatorname{chartCost}(Y))^N$. The exponent is independent of $Y$. See [`standard_power_special_height` and `square_power_special_height`](../ZilberPink/HeckeDegreePowers.lean). These statements use no period jet or isogeny bound. The exponent is existential. The estimate does not bound the chart costs themselves.

For a finite family of regular Legendre parameters equivariant over the algebraic numbers, [`Presentation.height_of_frozen`](../ZilberPink/HeckeDegreeHeight.lean) gives a more general estimate. Assume a smooth stable irreducible model and the integral elliptic presentation. On any arithmetic irreducible $Y$, take $b\ge 2+\operatorname{chartCost}(Y)$ bounding the least match indices between parameters **both constant on $Y$** with first parameter non-CM. Then the intrinsic height of $Y$ is at most $b^N$ for an exponent uniform in $Y,b$. [A full-dimensional pattern](../ZilberPink/HeckeDegreeSpecial.lean) cannot have a frozen non-CM parameter. Its class could be represented by a constant coordinate in a finite-fiber projection, contradicting the dimension of the image. This applies in particular to all special members of the indicated powers.

The argument uses the following facts.

* [`matchIndex_le_degree`](../ZilberPink/HeckeDegreePoint.lean) bounds the least index by $\deg_2 P$ for every nonzero arithmetic equation $P$ in the two $j$-values if either parameter is transcendental. The [integral diagonal reduction](../ZilberPink/HeckeDegreeDiagonal.lean) gives the [sheet](../ZilberPink/HeckeDegreeSheet.lean) $(j(nt),j(t))$ at the least positive determinant $n$. Conjugation over the algebraic numbers and analytic uniqueness force vanishing on this sheet. If every second degree is below $n$, the [cusp orders](../ZilberPink/HeckeDegreeGrowth.lean) of distinct monomials differ, so the leading coefficient cannot cancel.
* For [fixed arithmetic scalar graphs](../ZilberPink/HeckeDegreeGraph.lean), [exact projection of implicit systems](../ZilberPink/HeckeDegreeProjection.lean) gives [polynomial budgets for elimination](../ZilberPink/HeckeDegreeUniform.lean). At an arithmetic generic point, a tuple whose image on the component contains no neighborhood of its value satisfies a nonzero arithmetic equation of this budget. When the tuple is classically continuous and the whole image has empty interior, [`thin_image_equation`](../ZilberPink/HeckeDegreeThin.lean) supplies one such equation throughout the component. Constant tuples have polynomial bounds on the degree of a common number field and on logarithmic heights. The proof takes a sequence violating every exponent, so the component budgets become subpower in the proposed bounds.
* [Arithmetic genericity](../ZilberPink/HeckeDegreeRegular.lean) forces an algebraic parameter value to be constant on the component. Matched generic pairs lie on rational correspondences with finite vertical slices. This yields the [moving determinant and fixed parameter estimates](../ZilberPink/HeckeDegreeMoving.lean). [`ArithmeticParameters.moving_match_bound`](../ZilberPink/HeckeDegreeLocus.lean) gives one bounded positive determinant working at every point of a moving pair matched throughout the component.

[`Presentation.optimalHeightBound_of_defect_le_one`](../ZilberPink/HeckeDegreePowers.lean) removes the height hypothesis on arithmetic irreducible inputs satisfying $\operatorname{sdim}(D)+a(Y)\le\operatorname{sdim}(Y)+1$, provided a regular map to the parameter space and the Legendre parameters jointly separate points. More generally [`regularParametersFinite_of_frozen`](../ZilberPink/HeckeDegreeWitnesses.lean) restricts the subpower determinant bit test to constant non-CM pairs on arithmetic optimal members. On a singleton all coordinates are constant. Applying `DeterminantBits.regularParametersFinite` with `determinantBound.bits` leaves only the two period jet tests.

### Equations with competing poles at infinity

[CuspBalanceConclusion](../ZilberPink/CuspBalanceConclusion.lean) proves
`PeriodSquare.zilberPink_of_monic` for every regular map from a smooth
irreducible model to the Legendre square satisfying
$P(j_1)=Q(j_2)$, where the two polynomials are monic of positive
degree. All coefficients may be complex. The conclusion holds for
all smooth regular pullbacks of the pair of variations. The more
general `zilberPink_of_lowerWeight` allows
$j_1^d-u j_2^e=R(j_1,j_2)$ whenever $d,e>0$, every
conjugate of $u$ has absolute value one, and each exponent
pair $(i,j)$ occurring in $R$ satisfies $ei+dj<de$.
For a curve of joint domain rank two these tests give finiteness of
the whole set of simultaneous CM parameters. The locus conclusion
itself needs no lower bound on the joint rank.

[Finite witnesses](../ZilberPink/CuspBalanceTwist.lean) reduce the
conjugate equations on CM pairs to finitely many twists.
[Conjugating the larger weighted discriminant](../ZilberPink/CuspBalancePrincipal.lean)
to its principal period exposes a relative gap in the two powers
of the absolute j-values. A lower term cannot close the gap for
large discriminants, since the principal value grows exponentially
in the square root of the discriminant. Thus either both indices are
bounded or [a common conjugation](../ZilberPink/CuspBalanceIndex.lean)
makes both periods principal and $d^2|D_1|=e^2|D_2|$. In the latter
case an integral fractional linear transformation of determinant
$4de$ relates the principal periods. Galois stability transports
the correspondence back to the original j-values.

[Interpolation at integral nodes](../ZilberPink/CuspBalanceHecke.lean)
produces a bivariate polynomial defining the full correspondence of
each positive determinant, including imprimitive matrices.
[Its intersection with any rank-two curve](../ZilberPink/CuspBalanceCurve.lean)
is finite because all its points have rank at most one. This last
assertion holds without the balance condition. For algebraic
parameters the [elliptic estimate](ELLIPTIC.md) separately bounds
the least match determinant in terms of the field degree and heights.

### Several slopes and finite CM limits in one equation

[CuspBranchesConclusion](../ZilberPink/CuspBranchesConclusion.lean)
proves the same pullback conclusion for

$$
  P(x)Q(y)\prod_{i\in I} (x^{d_i} - u_i y^{e_i}) = R(x,y),
  \qquad (x,y)=(j_1,j_2).
$$

Here $P,Q$ are nonzero complex polynomials whose roots are
singular moduli. Either polynomial can be constant. The list of
oblique factors is finite, the orders are positive, and every field
conjugate of each $u_i$ has absolute value one. Slopes and factors
may repeat. The condition on the remainder is explicit. For each
monomial $x^a y^b$ occurring in $R$ there must be rational
$t_i\in[0,1]$ such that

$$
  a<\deg P+\sum_i t_i d_i,\qquad
  b<\deg Q+\sum_i (1-t_i)e_i.
$$

[Below](../ZilberPink/CuspBranchesPolygon.lean) writes these inequalities
with a common positive denominator for each monomial. They give a
power saving relative to the product of the maximal monomial sizes.
For instance $(x^2-y)(x-y^2)+cxy=0$ allows any complex $c$,
with both $t_i=1/2$ for the lower term.

The larger **unweighted** discriminant now supplies a common
conjugation for all factors. If the two weighted imaginary parts
coincide for any oblique factor, the other quadratic form has
[bounded first coefficient](../ZilberPink/CuspBranchesGap.lean),
giving a bounded determinant. Otherwise
[the relative gaps](../ZilberPink/CuspBranchesPrincipal.lean)
cost only powers of the discriminant, as do
[the axis factors](../ZilberPink/CuspBranchesAxis.lean) away from
their zeros. These losses cannot absorb the power saving.
The [arithmetic alternative](../ZilberPink/CuspBranchesEquation.lean)
is a bound on one of the two discriminants or a match of bounded
determinant. Any of these cases contributes finitely many CM pairs
to a curve of joint rank two. The extension below treats arbitrary nonzero oblique coefficients. Finite non-CM limits are handled by the [period approximation estimate](#finiteness-on-the-legendre-square).

## Complex oblique slopes

[CuspGeneralConclusion](../ZilberPink/CuspGeneralConclusion.lean) removes the condition on the absolute values of oblique coefficients and their conjugates. [The updated criterion](../ZilberPink/CuspGeneralEquation.lean) requires each such coefficient to be nonzero. It keeps the positive integral orders, the axis condition that all roots be singular moduli, and the strict Newton polygon bound on the remainder.

[Specialization](../ZilberPink/CuspGeneralSpecialize.lean) fixes all algebraic numbers, preserves nonzero coefficients by adjoining their inverses, and preserves the same equation on every algebraic zero pair after adjusting the remainder. In particular all simultaneous CM points still satisfy the specialized equation. In a dominant conjugate, the previous gap estimate applies to each coefficient of norm one. For the other coefficients, [the cusp estimate](../ZilberPink/CuspGeneralExp.lean) uses the logarithm of the norm, which is the logarithm of a positive algebraic number. [Passing to actual modular invariants](../ZilberPink/CuspGeneralPrincipal.lean) and [multiplying the resulting inequalities](../ZilberPink/CuspGeneralProduct.lean) gives a loss absorbed by [strictly interior exponents](../ZilberPink/CuspGeneralLower.lean). This applies to arbitrary complex coefficients of the initial oblique factors, including transcendental coefficients.

## A quantitative logarithm estimate

Fix a complex exponential period `w` of norm at least one and `γ` such that `α = exp(wγ)` is algebraic of infinite multiplicative order. [RatioLogUniform](../ZilberPink/RatioLogUniform.lean) proves that, for any fixed degree bound and all sufficiently large `m`, the distance from `γ` to every algebraic approximant in [the specified format](../ZilberPink/RatioLogFormat.lean) is greater than `2^(-m^12)`. The approximant belongs to a number field within the degree bound. Multiplication by some positive integer at most `2^m` must make it integral with all conjugates bounded by `2^m` in norm. The cutoff may depend on the fixed complex numbers and the degree bound. In particular `γ` is transcendental.

The proof uses the classical [Gelfond–Schneider method](https://encyclopediaofmath.org/wiki/Gel%27fond-Schneider_method). The displayed exponent comes from the estimates in this library. [Counting in all embeddings](../ZilberPink/RatioLogPigeon.lean) and [an integral kernel vector](../ZilberPink/RatioLogSiegel.lean) give [exact initial zeros](../ZilberPink/RatioLogArithmetic.lean) of the algebraic table on a grid. The corresponding [exponential sum](../ZilberPink/RatioLogSignal.lean) has small Taylor coefficients at integer nodes if the approximation is too close. [Division outside disks around the nodes](../ZilberPink/RatioLogPropagation.lean) and Cauchy's estimate propagate the bounds. [One more row vanishes exactly](../ZilberPink/RatioLogStep.lean) by the number field height bound. [Iteration](../ZilberPink/RatioLogBound.lean) contradicts [two Vandermonde inversions](../ZilberPink/RatioLogInversion.lean). The theorem does not assume a lower bound on linear forms in logarithms.

[RatioLogCusp](../ZilberPink/RatioLogCusp.lean) applies the result to logarithms of positive algebraic numbers other than one and to combinations of [two quadratic radicals](../ZilberPink/RatioLogRadical.lean). [RatioLogRate](../ZilberPink/RatioLogRate.lean) checks that every fixed power of the resulting loss grows more slowly than `exp(c√n)` for each `c > 0`.

## Curves in the modular square and their behavior at infinity

[CuspFaceConclusion](../ZilberPink/CuspFaceConclusion.lean) gives a simpler condition using two nonzero complex polynomial equations. The first is read in the coordinates `(j₁,j₂)`, the second in `(j₂,j₁)`. In each equation the leading coefficient in the first variable is a polynomial in the second. Every root of that coefficient must be a singular modulus. Constant nonzero coefficients qualify. No hypothesis on the lower coefficients or their degrees is required. The two equations need only hold on simultaneous CM points of the closed input for the finite optima statement. If they hold on the image of a regular map from a smooth model, the pulled back pair satisfies the pullback Zilber–Pink conclusion. A special case is `P(j₁) = Q(j₂)` for any two nonconstant complex polynomials.

[The more general alternative](../ZilberPink/CuspFaceEscape.lean) uses just one arbitrary nonzero complex polynomial `P`. Suppose the first modular invariant is the principal modulus of discriminant `-n` and the second has discriminant of absolute value at most `n`. For all sufficiently large `n`, simultaneous CM solutions either satisfy a Hecke correspondence with bounded determinant or have bounded second invariant `y` with `|P.leadingCoeff(y)|` bounded by a constant divided by the size of the principal modulus. The constants and cutoff may depend on the equation.

[Specializing](../ZilberPink/CuspFaceEquation.lean) gives a nonzero equation over the algebraic numbers valid for all algebraic zero pairs of the original equation. With both coordinates large, cancellation requires [two terms of comparable size](../ZilberPink/CuspFaceForm.lean) in the specialized equation. This gives a finite choice of positive orders `d,e` and a [parametrization](../ZilberPink/CuspFaceSlope.lean) by `x = t^e`, `y = v t^d` with `v` in a fixed compact annulus. The sum of the coefficients of the highest powers of `t` is a [nonzero polynomial in v](../ZilberPink/CuspFaceUpper.lean) of size at most a constant divided by `|t|`. Outside bounded Hecke matches the [logarithm estimate at each algebraic root](../ZilberPink/CuspFaceRoots.lean) gives a [contradictory lower bound](../ZilberPink/CuspFaceLower.lean). For bounded second invariant the estimate on the leading polynomial uses the original complex equation.

[CuspFaceReduction](../ZilberPink/CuspFaceReduction.lean) derives the entire Legendre square pullback conclusion from the following single approximation hypothesis. For each fixed algebraic value `c` that is not a singular modulus, each nonnegative integer `k` and each real `A`, there must be a discriminant threshold `B` such that for all sufficiently large `n` one has

$$|j_{\rm principal}(-n)|\,|j(y)-c|^k>A$$

for every CM parameter `y` of absolute discriminant greater than `B` and at most `n`. [The singular-modulus case](../ZilberPink/CuspFaceLeading.lean) is proved. The reduction constructs [nonzero equations on every curve](../ZilberPink/CuspFaceCurve.lean) using the dimension of its regular image in the affine plane. The proof below supplies the separation at finite non-CM values, using elliptic functions.

## Finiteness on the Legendre square

[SchneiderConclusion](../ZilberPink/SchneiderConclusion.lean) proves `Legendre.PeriodSquare.finiteOptima` and `Legendre.PeriodSquare.zilberPink` without a comparison hypothesis. The variation is the direct sum of the two coordinate Legendre systems on $(\mathbb C\setminus\{0,1\})^2$. The first theorem gives finitely many optimal subvarieties inside **each** closed input. The [second](../ZilberPink/PullbackZilberPink.lean) gives the finite-union conclusion for the sheaf definition of atypicality at every eligible arithmetic level of every regular pullback to a smooth irreducible model.

[AndreLegendre](../ZilberPink/AndreLegendre.lean) also states the result directly in terms of complex multiplication. An irreducible closed curve contains infinitely many simultaneous CM parameters if and only if it is a [CM coordinate line or the Zariski closure of a rational period correspondence germ](../ZilberPink/CorrespondencePointCurves.lean). More generally, an irreducible closed subset of the square is special if and only if its simultaneous CM parameters are Zariski dense in it. The [converse for curves](../ZilberPink/AndreSpecialCurves.lean) uses the density of quadratic slopes and openness of the local period coordinate. The curves need no field of definition hypothesis. This is the Legendre-coordinate form of [André’s theorem on pairs of singular moduli](https://doi.org/10.1515/crll.1998.505.203).

### The approximation estimate

Fix a nonquadratic $\tau$ in the upper half-plane with algebraic $j(\tau)$ and an integer degree bound $d$. For all sufficiently large integers $m$, [`Schneider.separation`](../ZilberPink/SchneiderConclusion.lean) gives

$$|\beta-\tau| > 2^{-m^{72}}$$

whenever $\beta$ belongs to a number field of degree at most $d$ and some positive integer $a\le 2^m$ makes $a\beta$ an algebraic integer with all conjugates of absolute value at most $2^m$. The threshold may depend on $\tau$ and $d$. Taking $\beta=\tau$ if $\tau$ were algebraic gives Schneider’s transcendence theorem in this normalization. For background see T. Schneider, *Arithmetische Untersuchungen elliptischer Integrale* (1937), and [S. David and N. Hirata-Kohno on linear forms in elliptic logarithms](https://doi.org/10.1515/CRELLE.2009.018). The proof here constructs a bound for the two periods directly.

Use the [rescaled elliptic function](../ZilberPink/SchneiderScaled.lean) $X=w^2\wp$ with periods $1,\tau$. Choose [a regular argument](../ZilberPink/SchneiderPole.lean) $u$ where $X(u)$ and $w^3\wp'(u)$ are algebraic and the latter is nonzero. The auxiliary function is $P(X(u+z),X(u+\beta z))$. It has two competing bounds on its order of vanishing.

* [Cubic differential equations](../ZilberPink/SchneiderCurve.lean) give an [integral recurrence](../ZilberPink/SchneiderRecurrence.lean) for the derivatives after scaling. The fixed entries and $\beta$ lie in [fields of uniformly bounded degree](../ZilberPink/SchneiderFields.lean). A [counting argument](../ZilberPink/SchneiderEntry.lean) produces a nonzero integer polynomial of degree below $m^{10}$ in each variable with the first $2m^{19}$ coefficients of the auxiliary function zero. If $|\beta-\tau|\le 2^{-m^{72}}$, [periodicity and interpolation](../ZilberPink/SchneiderExtrapolation.lean) at $m^2$ integer nodes bound the next two Taylor coefficients. [The product formula](../ZilberPink/SchneiderArithmetic.lean) forces both to vanish. The [estimates](../ZilberPink/SchneiderMargins.lean) allow [iteration](../ZilberPink/SchneiderPropagation.lean) up to order $2m^{66}$.
* [The multiplicity bound](../ZilberPink/SchneiderMultiplicity.lean) guarantees a nonzero Taylor coefficient of order at most $(m^{10}+2)^6\le m^{66}$. Crucially, an irreducible equation involving both coordinates cannot be tangent to the pair of cubic flows. Otherwise, [choosing a sign of the second direction at a smooth point](../ZilberPink/SchneiderIrrational.lean) would yield a polynomial identity along translated elliptic functions. [Translation by periods](../ZilberPink/SchneiderTranslate.lean) would make the lattices commensurable under multiplication by a nonreal number, [forcing a quadratic equation for $\tau$](../ZilberPink/SchneiderPeriods.lean).

[Local analytic estimates](../ZilberPink/SchneiderLocal.lean) transfer separation of periods to separation of $j$-values, including at possible critical points by using finite order of vanishing. Reduced CM periods of absolute discriminant at most $n$ [fit the degree-two bound](../ZilberPink/SchneiderQuadratic.lean) with $m=O(\log n)$. [A compact truncated modular domain and the estimate at the cusp](../ZilberPink/SchneiderReduction.lean) give the required uniform bound over these CM periods for each fixed algebraic non-CM value. The exponential size of the principal modulus dominates every fixed power of the reciprocal error. This [discharges the remaining hypothesis on the modular square](../ZilberPink/CuspFaceReduction.lean). The proof gives neither an explicit enumeration of the exceptional pairs nor the finiteness statement for arbitrary variations or all higher powers.

## Modular equations, period models and larger tuples

[The scalar criterion](../ZilberPink/AndreModular.lean) uses an arbitrary complex bivariate polynomial $P$. There are infinitely many **distinct pairs of singular moduli** where it vanishes exactly when at least one of the following holds.

* It vanishes identically on a vertical or horizontal line whose fixed coordinate is a singular modulus.
* There is an integral two-by-two matrix $H$ of positive determinant with $P(j(z),j(H z))=0$ for every $z$ in the upper half-plane. Here $H z$ is the fractional linear action.

This formulation does not require irreducibility or algebraic coefficients. It uses the [global identity on the upper half-plane](../ZilberPink/AndreModularBranch.lean) that follows from the polynomial equation on a single rational correspondence germ. The [definition of singular modulus](../ZilberPink/AndreModularBranch.lean) uses $j$ of an imaginary quadratic argument.

[The algebraic period formulation](../ZilberPink/AndreFactored.lean) gives finite union for any supplied algebraic factor of a regular pullback of the Legendre square at a domain level. It uses the reduced Zariski image of the factor, its algebraic dimensions and the local regular-ring singularity test. For two regular parameters of generic orbit dimension two, the [ordered product level](../ZilberPink/BBTSquareDomain.lean) is arithmetic and the two $j$-invariants [give such a factor](../ZilberPink/AndrePeriodPullback.lean). Restricting to the reduced image gives a dominant factor. No assumption that the period image fills the plane is required.

[The centered dilation](../ZilberPink/AndreDilation.lean) $t\mapsto(t,1/2+c(t-1/2))$ has a finite simultaneous CM set for every $c\ne 0,1,-1$. In particular, `Dilation.half_finite` proves finiteness and membership of $t=1/2$ at the rational slope $c=1/2$. The moving rank-six variation has finite optima. At every domain level its atypical locus is a finite union, and the center is an atypical point. These results do not enumerate all the points at rational slope.

### Several elliptic parameters

[AndreParameters](../ZilberPink/AndreParameters.lean) treats a finite tuple of regular Legendre parameters on a smooth irreducible model. Inside any irreducible closed input $Y$ of generic orbit dimension at least two, only finitely many irreducible divisors have all parameters CM. Indeed, two coordinates are non-CM and unrelated at a point attaining the generic orbit dimension. Every simultaneous CM divisor is optimal for the pullback of that pair. For a curve this gives finiteness of simultaneous CM points regardless of how many independent period classes occur generically.

For a closed input whose components each have at most two independent non-CM period classes generically, [all optima are finite in number](../ZilberPink/AndreParametersOptima.lean). A strict improvement in source defect below an irreducible such input is possible only for a divisor of orbit dimension zero. If the generic orbit dimension on the entire base is at most two, this proves the pullback Zilber–Pink conclusion for the tuple.

[AndreParametersPowers](../ZilberPink/AndreParametersPowers.lean) proves density of simultaneous CM points on every special subvariety of every finite power of the Legendre line. A [rational correspondence on a germ](../ZilberPink/AndreParametersPattern.lean) lies on a fixed Hecke determinant locus throughout its Zariski closure. Projection to one coordinate per independent non-CM class then [has finite fibers and is dominant](../ZilberPink/AndreParametersDense.lean). In ordinary powers, Zariski density of simultaneous CM points also implies specialness for **every curve**, and for higher-dimensional inputs of generic orbit dimension at most two. This does not settle arbitrary intersections with several isogeny relations among non-CM coordinates.

### Arbitrary integral elliptic variations

[EllipticModularConclusion](../ZilberPink/EllipticModularConclusion.lean)
proves `Variation.IsElliptic.zilberPink_pair` for any two polarized integral
rank-two systems on a smooth irreducible model. Each has weight one and
types `(1,0)` and `(0,1)`, in either order. The theorem includes every
regular pullback and every allowed arithmetic level of the pullback.
`IsElliptic.finiteOptima_pair` works on all closed inputs.
`IsElliptic.factored_pair` gives the image formulation whenever an
algebraic period factor is supplied. Neither of the first two statements
requires a period model, a compact base or a Legendre parameter map.

For a finite sum, `Legendre.Factors.ellipticSum_zilberPink` assumes
generic orbit dimension at most two. The closed-input version
`ellipticSum_finite_optima` only needs that bound on the components of
the input. [EllipticModularCM](../ZilberPink/EllipticModularCM.lean) drops the
upper bound for the simultaneous CM test. On a subvariety of generic
orbit dimension at least two, only finitely many divisors can have zero
orbit dimension. On a curve with that independence condition, only
finitely many points have all summands of orbit rank zero. This test
does not cover every possible drop of rank for longer tuples.

[EllipticModularSystems](../ZilberPink/EllipticModularSystems.lean)
constructs half-plane charts after changing to a reference marking,
orienting the alternating form and ordering the Hodge basis.
The identification of pure Hodge pieces uses integral changes of marking.
[EllipticModularValues](../ZilberPink/EllipticModularValues.lean)
identifies the classical modular invariant with a single-valued
holomorphic function of the base point. Its fibers are Zariski closed
by the period fiber theorem in period dimension at most one.
[EllipticModularGraphs](../ZilberPink/EllipticModularGraphs.lean)
uses meromorphic test disks and the omission lemma to deduce closedness
of the graph from closedness of individual fibers.

Equating modular invariants in
[EllipticModularLifts](../ZilberPink/EllipticModularLifts.lean) gives a
closed correspondence with a tuple of Legendre parameters. Every point
of the base has a nonempty finite fiber. The modular invariants preserve
the count of rational projective classes of nonquadratic Hodge lines,
so pointwise orbit ranks agree. The general
[transfer theorem](../ZilberPink/EllipticModularTransfer.lean) lifts each
optimum to one of the same source and orbit dimensions over the
correspondence. This allows [the Legendre finiteness
theorem](../ZilberPink/AndreParametersOptima.lean) to apply even when the
correspondence is singular or reducible.

[EllipticPowerTest](../ZilberPink/EllipticPowerTest.lean) gives another
route that extends to a weight-one system of arbitrary rank. In
`Legendre.Factors.PointDecomposable.zilberPink_of_domain_le_two`,
at each point there must be a finite family of rational elliptic
quotients intertwining the Hodge tori. An element of the point Lie
algebra preserves the filtration if and only if all its images do.
The quotient maps and the number of factors may vary from point to
point. One quotient per nonquadratic rational projective class
suffices, so the power of the Legendre line needed to match that
point has exponent equal to the point orbit rank. For ranks at most
two, finiteness on those powers already holds.
[EllipticPowerInputs](../ZilberPink/EllipticPowerInputs.lean) only needs
the decompositions and the point-rank bound on the given closed input.

## Arithmetic heights with complex Hodge filtrations

Let `M` be smooth, irreducible and stable over the algebraic numbers. Write `b(Z) = 2 + M.chartCost Z` for an arithmetic subvariety. The variation can be defined using complex filtrations.

* [Scalar graph values](../ZilberPink/ComparisonCostScalar.lean) have number field degree and logarithmic height bounded by a fixed power of `b({x})` whenever both the point and the value are algebraic. Only Zariski closedness of the complex graph is needed. [Linear functionals on the coefficients](../ZilberPink/ComparisonCostEquations.lean) and Noetherianity give a finite system over the algebraic numbers that agrees on algebraic tuples. [One scalar fiber](../ZilberPink/ComparisonCostFiber.lean) then gives a polynomial with controlled coefficients and a root bound. No assertion of algebraicity of arbitrary values is needed.
* For an arbitrary integral elliptic variation the [global modular invariant](../ZilberPink/ComparisonCostElliptic.lean) has such a graph. Its value at a CM point is algebraic. The conjugate at the principal form bounds the primitive discriminant by a power of the arithmetic singleton budget. [Integral changes of marking](../ZilberPink/ComparisonCostMarking.lean) give the grading estimate in a common polarization. [Single systems](../ZilberPink/ComparisonCostTuple.lean) have polynomial intrinsic height at every algebraic point. At non-CM points their intrinsic height equals that of the whole base.
* [Every arithmetic subvariety](../ZilberPink/ComparisonCostSample.lean) contains an algebraic point of budget at most a fixed power of `b(Z)`. This uses separated sheets, rounding in a bounded chart and exclusion of the missing boundary. [Period rank zero](../ZilberPink/ComparisonCostFlat.lean) makes this point generic for the group. For any variation of period rank at most one, polynomial intrinsic height at the arithmetic points of a closed input suffices for the optimal height bound on that input.
* For a finite sum of arbitrary integral elliptic variations, [the basis and height theorems](../ZilberPink/ComparisonCostConclusion.lean) apply unconditionally to **every arithmetic subvariety of orbit rank zero**. At each of its points, including transcendental points, one integral isometry into a common polarization works for all tensor formats. In each fixed format the integral Hodge vectors admit a complex basis of their span with entries bounded by a power of `b(Z)`. The exponent is uniform in the subvariety and point. There is no bound on the size of the change of marking or a claim that the basis generates the saturated lattice over the integers. The same sum has polynomial optimal height on every closed input whose arithmetic subvarieties have orbit rank at most two. A proper optimum there has orbit rank zero, and the maximal arithmetic components form a finite set.

These bounds concern a fixed model and variation. The general low-cost Hodge comparison for arbitrary variations and arbitrary orbit ranks remains open.

## Uniform index for transcendental matches

Fix a model stable over the algebraic numbers and two scalar functions with Zariski closed complex graphs. Take their values at a base point defined over the algebraic numbers. If the values are the modular invariants of two Legendre parameters, at least one of which is transcendental, the [least positive determinant of a match](../ZilberPink/ComparisonOrbitIndex.lean) is bounded by a **constant independent of the point**. The index is zero when there is no match.

* [Noetherian induction on the domain](../ZilberPink/ComparisonOrbitGraph.lean) reduces any fixed finite list of closed scalar graphs to finitely many rational expressions on locally closed pieces. At an algebraic input their numerators and denominators are linear forms in a [fixed tuple of complex coefficients](../ZilberPink/ComparisonOrbitCoefficients.lean). Conjugation over the algebraic numbers moves only that tuple. [Uniform elimination](../ZilberPink/ComparisonOrbitProjection.lean) bounds the degrees needed to define the Zariski closure of the orbit of the resulting values. This controls degrees of complex equations. It gives no absolute bound on coefficient heights.
* [The modular equation](../ZilberPink/ComparisonOrbitHecke.lean) shows that a matched pair has a proper orbit closure. A nonzero bounded-degree equation therefore vanishes on its entire orbit. If one parameter is transcendental, the least-determinant Hecke sheet consists of specializations of the two invariants. Its cusp order gives the lower bound on the degree of this equation.
* [Integral markings for arbitrary elliptic sums](../ZilberPink/ComparisonOrbitMarkings.lean) and [the grading estimate](../ZilberPink/ComparisonOrbitHeight.lean) convert this into a quantitative result for [all integral Hodge spaces](../ZilberPink/ComparisonOrbitConclusion.lean). At an arithmetic point supply a determinant budget only for related non-CM factors with **distinct algebraic modular invariants**. In one integral marking each fixed tensor format has a basis of its complex span with integral entries bounded by a power of the larger of this budget and the singleton budget. The intrinsic height satisfies such a bound as well. When no such pair occurs, these are polynomial bounds in the singleton budget alone.
* [`determinantBound`](../ZilberPink/Elliptic/Estimate.lean) covers the remaining pairs. The [fixed modular equation for the Legendre parameter](../ZilberPink/ComparisonOrbitLegendre.lean) controls its cost from that of its invariant. Thus `ellipticSum_height_of_determinants` gives polynomial bounds in the singleton budget on any smooth stable irreducible base, without a descent hypothesis on the variations.

## Moving elliptic factors over an arithmetic subvariety

Fix a smooth irreducible base stable over the algebraic numbers. The integral elliptic systems on it can have arbitrary complex modular invariant graphs. Consider two such systems that are rationally related pointwise on a subvariety `Z` defined over the algebraic numbers. If their modular invariants are **not both algebraic constants on `Z`**, [one Hecke correspondence](../ZilberPink/ComparisonMovingIndex.lean) works on the whole of `Z` with positive index at most a power of `2 + M.chartCost Z`. The exponent depends on the base and the two systems. The matrix realizing the correspondence may vary.

If at one point a [fixed bound on the determinant fails](../ZilberPink/ComparisonMovingLarge.lean), it fails in a neighborhood. At arithmetic points of `Z` in that neighborhood both values must be algebraic by the uniform transcendental bound. This puts the original point in the classical closure of the arithmetic part of each graph. On that part [fixed equations over the algebraic numbers](../ZilberPink/ComparisonMovingPart.lean) determine the output uniquely. The [projection of the equations of small cost](../ZilberPink/ComparisonMovingEstimate.lean) supplies a nonzero polynomial of bounded degree on the pair of values at a point generic over the algebraic numbers. The cusp order then bounds the index. A [simultaneous generic choice](../ZilberPink/ComparisonMovingPattern.lean) ensures that the match persists on `Z` and that the point has [maximal group dimension](../ZilberPink/ComparisonMovingRank.lean).

For any fixed finite sum of integral elliptic systems, [the subvariety estimate](../ZilberPink/ComparisonMovingConclusion.lean) requires a determinant budget only for related non-CM factors with **distinct algebraic invariants constant on `Z`**. Applying `determinantBound` at [one arithmetic point of small cost](../ZilberPink/ComparisonMovingFrozen.lean) supplies this budget. The [unconditional result](../ZilberPink/Elliptic/Consequences.lean) bounds the intrinsic height of every arithmetic `Z` by a fixed power of `2 + M.chartCost Z`. At each point of maximal group dimension in `Z`, one integral isometry to a fixed reference polarization works for all tensor formats. In each fixed format the integral Hodge vectors contain a basis of their complex span with coordinates bounded by a power of the same cost. The exponent may depend on the format.

When `p(Z) = a(Z)`, **no determinant estimate is needed**. A [pointwise rational Hodge quotient](../ZilberPink/ComparisonMovingQuotient.lean) can be made constant locally by choosing it at a largest joint point group on a parameter ball. A [frozen non-CM quotient](../ZilberPink/ComparisonMovingFull.lean) would force strictly positive period defect. Thus [the bounds in chart cost alone](../ZilberPink/ComparisonMovingBases.lean) apply, including to all arithmetic members of the numerical locus when the ambient period defect is at most one. The criterion for optima there also takes account of the possible difference between source and period dimensions.

For finiteness on an arithmetic input, [subpower bit lengths](../ZilberPink/ComparisonMovingBits.lean) of the determinants suffice for the height step. [FrozenMatchBits.witnesses](../ZilberPink/ComparisonMovingWitnesses.lean) restricts the test to the frozen pairs on arithmetic optima. For a finite sum, `determinantBound.bits` supplies the more uniform premise `DeterminantBits`. The corollary still assumes `HasDropJetPatches` and `MotionEscapeTest`.

## Arithmetic envelopes and modular powers

Take a smooth irreducible model stable over the algebraic numbers. Write `env Y` for the smallest closed set defined over the algebraic numbers containing the irreducible closed input `Y`. It is itself irreducible. [ArithmeticGainLower](../ZilberPink/ArithmeticGainLower.lean) constructs a proper closed subset `E ⊊ Y` such that
`dim(env Z) − dim Z ≥ dim(env Y) − dim Y` for every irreducible closed `Z ⊆ Y` **meeting the complement of E**. It spreads the equations of `Y` over their coefficients and compares dimensions under the two projections. A conjugate fiber avoids an exceptional set in the first comparison.

If **all special subvarieties of the variation are defined over the algebraic numbers**, taking envelopes preserves generic orbit dimension. Off `E`, every strict drop of source defect `a − dim` then gives an arithmetic strict drop in the envelope. [ArithmeticGainDrops](../ZilberPink/ArithmeticGainDrops.lean) pulls a non-density bound back after conjugation. [ArithmeticGainFinite](../ZilberPink/ArithmeticGainFinite.lean) proves that testing arithmetic drops on irreducible arithmetic inputs suffices for finiteness of optima on all closed inputs in this **same model**. The variation itself need not be known to descend. The special-subvariety hypothesis is essential to this argument and is not established here for general variations on stable bases.

[ArithmeticGainModular](../ZilberPink/ArithmeticGainModular.lean) applies this to the standard Legendre systems. Special envelopes give non-density in every power, and finiteness of source-defect optima whenever the input is a curve or has generic orbit dimension at most three. In particular this covers every irreducible nonarithmetic surface of orbit dimension at most three in an ordinary power. [ArithmeticGainThree](../ZilberPink/ArithmeticGainThree.lean) proves the step from non-density to finiteness at orbit dimension three by counting simultaneous CM divisors inside the proper exceptional set. [ArithmeticGainCylinder](../ZilberPink/ArithmeticGainCylinder.lean) also allows projection to selected slots when this preserves the source defect of the envelope and the projected closure has orbit dimension at most two. No bound on arithmetic heights or escape of periods enters these proofs.

Spreading and descent of unlikely intersections have substantial precedents. See [Barroero–Dill, Theorem 10.7](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-barroero-dill-FINAL.pdf#page=39) on base change for distinguished categories and [Klingler–Tayou, Theorems 1.6, 1.12 and 4.1](https://arxiv.org/pdf/2504.00865) on mixed Shimura and geometric variations. For related modular non-density results under non-definability assumptions on coordinate projections, see [Pila, Theorem 1.4](https://ora.ox.ac.uk/objects/uuid%3A0499cfff-a7b6-41f3-943d-4274b958a0d5/files/m42c0bfa0cf309720556489a775b44645) and [Aslanyan–Eterović–Fowler, Theorem 1.1 and §1.1](https://arxiv.org/pdf/2509.03160). The Lean results use the explicit envelope and projection hypotheses above. They do not formalize those authors’ full theorems.

### Every nonarithmetic input in the Legendre cube

[TriangleCuspOptima](../ZilberPink/TriangleCuspOptima.lean) removes the special-envelope condition at orbit dimension three. For **any irreducible closed subvariety not defined over the algebraic numbers** in the third ordinary Legendre power, the set of source-defect optima is finite. The same statement holds in any ordinary power if the generic orbit dimension of the input is at most three. It does not require asymmetry, a specified degeneration, or the selection of arithmetic germs. The proof also works with injective regular Legendre coordinates on an arbitrary stable smooth model when the coordinate values commute with arithmetic conjugation.

The dimension gain of a nonarithmetic input is at least one. [TriangleCuspGain](../ZilberPink/TriangleCuspGain.lean) shows that one need only bound positive-dimensional drops in its envelope. At orbit dimension three, the hard case is a surface and the possible positive-dimensional drops are curves of orbit dimension at most one. [TriangleCuspSurface](../ZilberPink/TriangleCuspSurface.lean) bounds these curves unconditionally, **also on arithmetic surfaces**. If a pair projection has small image, the rank-two theorem applies. Otherwise, away from a proper closed subset, at least two coordinates vary on each curve.

For a triple of related periods, [TriangleCuspPrimitive](../ZilberPink/TriangleCuspPrimitive.lean) chooses one cusp making the first columns of both primitive matrices primitive. Three directions suffice at each prime, including two. Modular invariance then gives the arguments $z,(z+a)/m,(z+b)/n$ with reduced translations. Substitute $z=mn\tau-a$ into a nonzero polynomial relation on the three $j$-values. The pole orders in the usual nome of $\tau$ are $mn,n,m$. When both denominators are large all leading monomials have the same first exponent. Two of them fix $m/n$ and the nonzero [face polynomial](../ZilberPink/TriangleCuspFace.lean) restricts the phase of $(b-a)/n$ to a finite set. Bounded translations at fixed ratio then give finitely many relative correspondences. [TriangleCuspFrozen](../ZilberPink/TriangleCuspFrozen.lean) handles one constant coordinate. Graphs where the polynomial does not vanish identically contribute at most countably many parameter values. [TriangleCuspMoving](../ZilberPink/TriangleCuspMoving.lean) excludes these on a moving curve by countable avoidance.

[TriangleCuspPoints](../ZilberPink/TriangleCuspPoints.lean) identifies an exact remaining test at generic orbit dimension at most three. Finiteness on an irreducible input is equivalent to Zariski non-density in it of the arithmetic points with orbit rank strictly below its source defect. On an arithmetic surface of dimension two and orbit dimension three these are simultaneous CM points. On an arithmetic curve of orbit dimension three the test includes rank-one points. These general arithmetic cases remain outside this proof.

[TriangleCuspSystems](../ZilberPink/TriangleCuspSystems.lean) transfers the conclusion along the finite correspondence of Legendre lifts. For three integral upper-half-plane systems on an arbitrary smooth model, containment of the joint classical $j$-values in an irreducible nonarithmetic affine curve suffices for the sheaf formulation on every regular pullback and arithmetic level. More generally the theorem accepts a finite list of upper-half-plane charts presenting the pointwise orbit ranks, with generic orbit dimension at most three. The condition is on the containing curve of $j$-values. A nonarithmetic source alone does not guarantee it.

Pila proved a related modular curve theorem in [*On a modular Fermat equation*, Theorem 1.4](https://ora.ox.ac.uk/objects/uuid%3A0499cfff-a7b6-41f3-943d-4274b958a0d5/files/m42c0bfa0cf309720556489a775b44645). [Aslanyan–Eterović–Fowler, Theorem 1.1 and §1.1](https://arxiv.org/pdf/2509.03160) give a broader non-density theorem and discuss earlier work. The special curves in a nonspecial modular hypersurface are also covered by [Pila’s André–Oort theorem for modular powers](https://annals.math.princeton.edu/2011/173-3/p11). The argument here proves the stated rank-three restriction directly and does not import a general André–Oort or functional transcendence theorem.

### Arithmetic inputs with no real direction at infinity

[RealCMHypersurface](../ZilberPink/RealCMHypersurface.lean) proves finiteness of the subvarieties optimal for $a(Z)-\dim Z$ on an irreducible input in **any ordinary Legendre power** if its source defect is at most one and the following test on its $j$-values holds. There must be a collection of complex polynomial equations vanishing on those values. After any field automorphism of $\mathbb C$, their highest-degree homogeneous parts must have no common nonzero real zero. A single equation with rational leading form definite over the reals suffices. Its lower coefficients can be arbitrary complex numbers. The defect bound holds automatically in codimension at most one. For example, [RealCMEven](../ZilberPink/RealCMEven.lean) handles $\sum_i j_i^{2m}=c$ with $m>0$, arbitrary $c\in\mathbb C$, any number of coordinates and repetitions allowed.

[RealCMLeading](../ZilberPink/RealCMLeading.lean) proves the simultaneous CM finiteness test without any dimension bound. Among infinitely many tuples select a slot of maximal discriminant magnitude $D$ and make it principal by a single field automorphism of the tuple. [RealCMImaginary](../ZilberPink/RealCMImaginary.lean) bounds the squared imaginary parts of **all** coordinates by a constant plus twice the modulus of that principal value. Indeed a nonreal value or its complex conjugate has a reduced representative with leading quadratic coefficient at least two. After normalization by the largest absolute value, a subsequence thus converges to a real unit vector. [RealCMConjugates](../ZilberPink/RealCMConjugates.lean) explains why the vector belongs to the directions at infinity of **one** conjugate system, even when the equations have transcendental coefficients. On algebraic tuples the equations have a finite replacement over the algebraic numbers. Matching automorphisms on these finitely many coefficients suffices.

[RealCMOptima](../ZilberPink/RealCMOptima.lean) uses the defect restriction only to conclude that proper optima have dimension equal to generic orbit rank. Simultaneous CM points are then Zariski dense in each such optimum. With only finitely many simultaneous CM points in the input, every proper optimum is one of these points. The argument gives no bound on the discriminants or number of points, and it does not handle arbitrary curves of defect two.

Related results include [Pila’s André–Oort theorem for modular powers](https://annals.math.princeton.edu/2011/173-3/p11), [Binyamini, *Some effective estimates for André–Oort*, Definition 2 and Corollaries 3–4](https://arxiv.org/pdf/1809.05302), and [*Some uniform effective results on André–Oort for sums of powers*, Theorems 1.2–1.3](https://arxiv.org/pdf/2405.06456). Binyamini uses degree nondegeneracy of hypersurfaces and certain diagonal restrictions. The Lean criterion here explicitly tests real zeros of conjugated leading forms. It makes no effectivity or novelty claim.

### Curves in arbitrary powers and the test on four coordinates

[DisjointCuspCurve](../ZilberPink/DisjointCuspCurve.lean) proves finiteness of the subvarieties optimal for the defect $a(Z)-\dim Z$ for an irreducible curve $Y$ in **any ordinary Legendre power** if
$$a(Y)\le \dim(\mathrm{env}\,Y)+1.$$
Here $\mathrm{env}\,Y$ is its smallest closed envelope over the algebraic numbers. A separate [projection criterion](../ZilberPink/DisjointCuspTests.lean) needs this inequality only on nonconstant projections to three or four coordinates whose orbit rank equals the number of coordinates. These results impose no bound on the rank or on the number of coordinates. [DisjointCuspSystems](../ZilberPink/DisjointCuspSystems.lean) gives the analytic Zilber–Pink conclusion on every regular pullback and arithmetic level if the $j$-values of a list of integral upper-half-plane systems lie on a curve $C$ whose arithmetic envelope has dimension at least the generic orbit rank of the list minus one. The base itself need not be a curve or be defined over the algebraic numbers.

The [divisor theorem](../ZilberPink/DisjointCuspDivisors.lean) is independent of arithmeticity. On **any input of source defect at most one** in a power of the modular curve, only finitely many divisors have smaller defect. A loss of two isogeny classes of elliptic curves without complex multiplication on specialization has a [witness](../ZilberPink/DisjointCuspClass.lean) on three or four formerly independent slots. In the three-slot case at most one class remains. In the four-slot case two disjoint pairs match. Off a proper closed set the projected divisor loses at most one dimension relative to the projection of the input. The disjoint case therefore fills the entire product of two correspondence curves inside a hypersurface.

The two curves contain uncountably many values parametrized respectively by Hecke sheets $(j(mz),j(z))$ and $(j(nw),j(w))$. Analytic continuation in each variable extends the hypersurface equation $P$ to the product of these sheets. [DisjointCuspPole](../ZilberPink/DisjointCuspPole.lean) substitutes $z=Dt$, $w=t$ for a sufficiently large integer $D$. Unless $m\le\deg_{X_2} P$ or $n\le\deg_{X_4} P$ (one-based indices), the pole orders of the support monomials are distinct. This contradicts cancellation of the leading term. The resulting bounded pair gives a finite union of proper closed sets. For a curve, the dimension-gain theorem takes every point drop outside a proper closed subset to a drop of codimension at most one in its envelope.

[DisjointCuspResidual](../ZilberPink/DisjointCuspResidual.lean) proves an **exact equivalence** for finiteness on all ordinary modular power curves. Neither test has a general proof in this library. In the second test, [only the case of arithmetic points on arithmetic curves remains](#two-disjoint-matches-on-a-surface).

* On an arithmetic curve of generic orbit rank three in the cube, algebraic points of strictly smaller defect must be non-dense.
* On a curve of generic orbit rank four in the fourth power whose arithmetic envelope has dimension at most two, only finitely many points may match slots 1 and 2 and simultaneously slots 3 and 4. The second test allows transcendental points and transcendental coefficients of the curve.

[Aslanyan–Eterović–Fowler, Theorem 1.1](https://arxiv.org/pdf/2509.03160) give non-density under geometric genericity of projections to $\dim Y+2$ slots. The Lean projection criterion above for curves also tests four-slot envelope dimensions. Finiteness of special divisors here is a restricted case of [Pila’s modular André–Oort theorem](https://annals.math.princeton.edu/2011/173-3/p11). See also [Klingler–Tayou, Theorems 1.6, 1.12 and 4.1](https://arxiv.org/pdf/2504.00865) and [Barroero–Dill, Theorem 10.7](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-barroero-dill-FINAL.pdf#page=39) for analogous arithmetic reductions. None of those broader results is used as a Lean premise.

## Arithmetic curves in all modular powers

For every $k\ge3$, [`exists_arithmetic_curve`](../ZilberPink/ModularValuationExamples.lean) gives an irreducible closed curve $Y$ over the algebraic numbers in the $k$th power of the twice-punctured Legendre line. Its period dimension is one, its generic orbit dimension is $k$, and its only optimum for the defect $a-\dim$ is $Y$ itself. [`exists_smooth_system`](../ZilberPink/ModularValuationSmooth.lean) gives the corresponding variation on a stable smooth curve and proves `PullbackZilberPink` for it.

Write $j_i$ for the classical invariant of the $i$th parameter. The [curve equations](../ZilberPink/ModularValuationGraph.lean) require $j_i=c_i+1/(t-a_i)$ for a common $t$ avoiding the poles, or $j_i=c_i$ for every $i$ at infinity. [`Pattern`](../ZilberPink/ModularValuationPattern.lean) prescribes membership of the shifts and pole differences in valuation rings and their maximal ideals. A [rational choice](../ZilberPink/ModularValuationRealize.lean) uses [distinct primes indexed by ordered pairs](../ZilberPink/ModularValuationArray.lean). The poles $a_i$ are positive integers and the shifts $c_i$ are reciprocals of positive integers. The union defined by the equations can be reducible. [Infinitely many full-rank parameters](../ZilberPink/ModularValuationSamples.lean) and [finite fibers of a slot projection](../ZilberPink/ModularValuationDimension.lean) give a component with the stated dimensions.

The arithmetic estimate works at every complex point. The [monic modular equation](../ZilberPink/ModularValuationHecke.lean) at each positive determinant has coefficients polynomial in the shifted invariant $J=j-768$ over the algebraic integers. Thus [matched periods](../ZilberPink/ModularValuationTransport.lean) have $j$-values belonging to exactly the same valuation rings of $\mathbb C$. Every quadratic period has integral $j$. At a place where all poles have distinct reductions, at most one reciprocal term can fail to be integral. Choosing two nonintegral shifts excludes two quadratic periods, one quadratic period and a disjoint match, or two disjoint matches. To exclude three matched periods, a second place makes two poles congruent and just one shift nonintegral. The two reciprocal terms must then have the same integrality status, and the third pole has different reduction. See [the rank estimate](../ZilberPink/ModularValuationRanks.lean) and the [classical modular background](CM.md#elliptic-periods-and-integral-modular-values).

Consequently the [residual tests](../ZilberPink/DisjointCuspResidual.lean) hold on these inputs. [`Pattern.arithmeticPoints` and `Pattern.coincidences_empty`](../ZilberPink/ModularValuationOptima.lean) give the cube test and exclude the fourth-power disjoint matches. [`Pattern.zilberPink`](../ZilberPink/ModularValuationSystem.lean) also applies on any smooth model with the stated elliptic rank presentation and equations for its modular invariants. The argument gives no estimate on arbitrary arithmetic curves or on the size of isogenies.

The orbit rank bound is sharp on every irreducible curve in the inverse image of these rational graphs under the coordinatewise $j$ map. For $k \ge 3$, [`ArrayData.curve_ranks`](../ZilberPink/ModularSharpFull.lean) proves that the generic orbit dimension on each curve is $k$. Infinitely many algebraic points have rank $k$ and infinitely many have rank $k-1$. [`ArrayData.infinite_drop`](../ZilberPink/ModularSharpPoints.lean) allows any one prescribed coordinate to have a quadratic period at the latter points. The [coordinate projection](../ZilberPink/ModularSharpFibers.lean) has finite fibers and misses only finitely many parameters. A drop of one at a point of a curve equals its source codimension, so it gives no strict improvement in the defect.

## Algebraic slopes at infinity

Let $Y$ be an irreducible closed input in any Legendre power. Suppose its source defect $a(Y)-\dim Y$ is at most one. This holds automatically for hypersurfaces. Let $E$ be any family of polynomial equations satisfied by its tuple of modular invariants $j_i$. Take their top homogeneous parts and apply any one field automorphism of $\mathbb C$ simultaneously to the coefficients. Suppose every nonzero real common zero of these forms is proportional to an algebraic vector and has at most one zero entry. Then [the set of optima in $Y$ is finite](../ZilberPink/RealCMRays.lean).

For instance, [the following equation suffices](../ZilberPink/RealCMDifferences.lean) when $n\ge 1$, the rational $r_i$ contain at most one zero, $b$ is any one index and $q$ has complex coefficients and degree less than $2n$.

$$
\sum_i (j_i-r_i j_b)^{2n}+q(j)=0 .
$$

In fact [a weaker condition on the directions](../ZilberPink/RealCMSlopes.lean) suffices. For each nonzero entry of a possible real direction, require either some algebraic ratio to another entry different from one, or algebraic ratios to all but at most one entry. The denominator in any such ratio must be nonzero.

Here is the key point. Suppose infinitely many simultaneous CM parameters have their $j$-tuple in a subset $A$ of the common zero set. [Lean produces](../ZilberPink/RealCMMainDirection.lean) an automorphism, a real direction $v$ of the conjugated top equations, an index $j$ with $v_j\ne 0$ and one $w\in A$. If $v_j=\alpha v_i$ for any algebraic $\alpha$, then $\alpha=1$ and $w_j=w_i$. This is simultaneous in all indices and algebraic numbers. Apply it with $A$ excluding tuples having at most two distinct values. This proves CM finiteness off [a closed locus of orbit rank at most two](../ZilberPink/RealCMTwoValues.lean). The defect hypothesis then permits the finiteness reduction using the square theorem.

Conjugate a modulus of largest discriminant to the principal one and rescale the tuple by its magnitude. The imaginary parts and the errors in the top equations are negligible at the logarithmic scale. The [slope estimate](../ZilberPink/RealCMObliqueGap.lean) uses [the quantitative logarithm argument](#a-quantitative-logarithm-estimate) to exclude spurious algebraic ratios even when the ordinary limit might have them. [A real solution avoiding countably many equations](../ZilberPink/RealScaleCountable.lean) realizes the required implications in $\mathbb R$.

For context, [Pila’s André–Oort theorem for products of modular curves](https://annals.math.princeton.edu/2011/173-3/p11) classifies the Zariski closures of arbitrary sets of simultaneous CM points. The Lean argument here covers only the stated cases and does not use that theorem as an axiom.

## Fields of definition for elliptic systems

Let the base be a nonempty principal affine open in any dimension defined by a polynomial over the algebraic numbers. For an integral elliptic variation of positive period rank, its modular invariant has an algebraic graph defined over the algebraic numbers. [EllipticFieldLines](../ZilberPink/EllipticFieldLines.lean) uses the punctured-line result on a chain of rational curves between algebraic points. The first nonconstant restriction determines the value on the preceding constant links. Classical density handles the case when every link is constant. [EllipticFieldGraph](../ZilberPink/EllipticFieldGraph.lean) descends the graph without requiring field automorphisms to be continuous in the classical topology. The argument also applies to stable smooth models satisfying the stated condition on rational curves.

In a finite sum of such variations the point orbit rank is invariant under field automorphisms fixing the algebraic numbers. [EllipticFieldCharts](../ZilberPink/EllipticFieldCharts.lean) compares Legendre parameters with the same modular invariants. [EllipticFieldBlocks](../ZilberPink/EllipticFieldBlocks.lean) deduces that every special subvariety is defined over the algebraic numbers. No independence among the factors is required.

For a sum that may include arbitrary constant periods, [MovingFieldRank](../ZilberPink/MovingFieldRank.lean) proves a general bound. Suppose that $W+C$ locally represents a weight-zero system $T$ with full monodromy Lie algebra and that $C$ has period rank zero. For every inclusion of subvarieties $Z\subseteq Y$, the orbit rank drop for $T$ is at most the drop for $W$. The proof first freezes $C$ and passes to endomorphisms. Generically the monodromy Lie algebra of $T$ acts independently of the frozen summand. Intersecting the independent Lie ideals for two projections and using monotonicity of rank increments gives the bound even on singular subvarieties.

Consequently [MovingFieldElliptic](../ZilberPink/MovingFieldElliptic.lean) proves arithmeticity of every special subvariety of the moving summand of **any** system locally represented by an elliptic sum on the principal open. For a full weight-zero system so represented, its excess at any point in that point's own arithmetic envelope is exactly minus the dimension of the envelope. The simultaneous positive-excess obstruction is therefore absent for these systems. This statement does not assert arithmeticity for a sum with nonarithmetic constant factors before passing to a full system.

[EllipticFieldPowers](../ZilberPink/EllipticFieldPowers.lean) shows that the arithmetic competitor test on the external square of the original sum implies finiteness of optima for all closed complex inputs on the base, and the corresponding result for regular pullbacks. The test on all external powers is equivalent to arithmetic joint finiteness. These criteria leave arithmetic competitor bounds open in general. The results do not supply the arithmetic point test or finiteness for unrestricted sums of elliptic variations.

### Two disjoint matches on a surface

The previous [test with a two-dimensional envelope](../ZilberPink/DisjointCuspResidual.lean) reduces to an **arithmetic curve and arithmetic points**. [HeckeSurfaceArithmetic](../ZilberPink/HeckeSurfaceArithmetic.lean) proves finiteness of simultaneous matches between slots 1 and 2 and between slots 3 and 4 on every nonarithmetic curve of generic orbit rank four in the fourth power of the twice-punctured Legendre line. On *any* curve of this rank, only finitely many such points fail to be defined over the algebraic numbers. These two statements do not require a uniform height or degree bound.

The resulting [equivalence](../ZilberPink/HeckeSurfaceArithmetic.lean) has two tests still unproved in general in Lean. Both range only over curves defined over the algebraic numbers, of orbit rank equal to the number of slots.

* In the cube, the algebraic points of strictly smaller source defect must be non-dense.
* In the fourth power, only finitely many algebraic points may have the two specified matches.

Together these are necessary and sufficient for finite optima on every irreducible modular power curve, and also for [finite optima of pointwise elliptically decomposable weight-one systems](../ZilberPink/ShortPowerElliptic.lean) of generic period rank at most one. The equivalence does not assert either arithmetic test.

The surface result used here is [HeckeSurface.finite_varying](../ZilberPink/HeckeSurfaceCurves.lean). On any irreducible surface with four regular Legendre coordinates, assume that at some point all four are non-CM and pairwise unmatched. Only finitely many irreducible curves within that surface have both matches everywhere and some varying coordinate. This also controls *all* such curves if the coordinate tuple is injective. In particular, a transcendental match on a full-rank curve with arithmetic envelope of dimension at most two generates [one of finitely many arithmetic curves](../ZilberPink/HeckeSurfaceEnvelope.lean), each meeting the input in a proper closed set.

Here is how the analytic rigidity applies. Varying matched slots [cover a Hecke sheet up to finitely many omitted values](../ZilberPink/HeckeLiftSheet.lean). The other outputs satisfy polynomial relations over the first two invariants. Normalizing the polynomials, listing their roots and [lifting the full list to periods](../ZilberPink/HeckeLiftRoots.lean) gives a common open product of disks with finitely many possible holomorphic branches. No simplicity of roots is assumed. [Countability and analytic continuation](../ZilberPink/HeckeLiftDetect.lean) select, for each admissible graph, a branch pair agreeing with actual points of the curve on an uncountable set. The rigidity theorem supplies a fixed rational match for any branch pair whose parameters are dense on an open set. [Clearing denominators](../ZilberPink/HeckeLiftCertificate.lean) puts all curves detected by that pair in one proper closed correspondence, so only finitely many occur. Any infinitely many remaining curves would have infinitely many sheet degrees, contradicting [density and Baire's theorem](../ZilberPink/HeckeLiftFinite.lean).

### Rigidity of a two-variable branch

Fix an infinite set of positive Hecke degrees. [HeckeDrive.dense](../ZilberPink/HeckeDriveDense.lean) gives density in the real parameters $(u,v,c)$ with $u>0$ of rational maps $z\mapsto v+uz/(1+cz)$ whose pairs of modular values lie on one of the given sheets. [Integer pivots](../ZilberPink/HeckeDriveTriangular.lean) with lower left entry one approximate an irrational positive slope. Shifts before and after the pivot vary the limiting intercept densely. Precomposition by modular transformations supplies the other denominator slopes.

Take holomorphic $f,g$ on a product of two open disks in the upper half plane. Suppose a family of rational maps $A$ sends the first disk into the second and, on each graph $(z,Az)$, a nonsingular rational fractional map carries $f$ to $g$. If the closure of the family contains a neighborhood of one admissible real parameter, [Driven.rigid](../ZilberPink/HeckeNullRigid.lean) supplies a **single** rational fractional map relating one of $(f,g)$, $(w,f)$ or $(w,g)$ on the whole product. Here $w$ denotes the second coordinate. Constant functions are allowed.

The [four-point identity](../ZilberPink/HeckeNullContinue.lean) extends from the real family to complex transformations. [Moving a pole](../ZilberPink/HeckeNullCollapse.lean) shows that the outputs either satisfy one fractional relation or depend on [separate variables](../ZilberPink/HeckeNullSeparate.lean). In the latter case [linearization](../ZilberPink/HeckeNullLinear.lean) makes each a fractional transformation. For [rational descent](../ZilberPink/HeckeNullDescent.lean), field automorphisms give polynomial identities among the matrix entries. These hold also at rank-one input matrices with an arbitrary image line. The proof only extends polynomial identities by continuity. It makes no continuity assumption on field automorphisms.

### Curves with nonarithmetic three-slot projections

There is also an unconditional [three-slot criterion](../ZilberPink/HeckeSurfaceGeneric.lean). On an irreducible curve equipped with any finite number of regular Legendre parameters presenting the variation, suppose every three-slot projection of dimension one and orbit rank three has image closure not defined over the algebraic numbers. Then the curve has finite optima. Indeed, an arithmetic four-slot projection of dimension one and orbit rank four would have an [arithmetic triple projection](../ZilberPink/HeckeSurfaceTriples.lean) of dimension one and orbit rank three. No four-slot genericity condition is needed.

[GeometricTriples.system](../ZilberPink/HeckeSurfaceInvariants.lean) gives a version directly in modular invariant coordinates for simultaneous upper-half-plane charts, on a smooth base of any dimension. The invariant tuple must lie in an irreducible closed input of dimension at most one. For each choice of three distinct slots of that input, the projected values must lie in either a single point or an irreducible curve not defined over the algebraic numbers. The conclusion is `PullbackZilberPink` for the simultaneous system. [GeometricTriples.zilberPink](../ZilberPink/HeckeSurfaceInvariants.lean) works for any variation with the same point orbit ranks. The geometric genericity and the non-density conclusion for modular curves were treated by [Pila, *On a modular Fermat equation*, Theorem 1.4](https://arxiv.org/pdf/1508.05050#page=4) and [Aslanyan–Eterović–Fowler, Theorem 1.1 and §1.1](https://arxiv.org/pdf/2509.03160). The proofs here do not import these theorems or establish its arbitrary-dimensional version.

### Divisors and contractions to arithmetic curves

Let an irreducible closed input $Y$ carry any finite tuple of regular Legendre parameters presenting the variation. A divisor $Z\subset Y$ is a strict source-defect drop precisely when the generic orbit dimension falls by at least two. [HeckeDivisor.finite_retaining](../ZilberPink/HeckeDivisorVertical.lean) proves there are only finitely many such divisors on which every parameter varying on $Y$ still varies. There is no upper bound on the dimension, rank or defect of $Y$. This includes the case when no parameter is constant on the divisor. Compare [Pila–Tsimerman, *Ax-Schanuel for the $j$-function*, Theorem 7.1](https://arxiv.org/pdf/1412.8255), on maximal strongly atypical subvarieties of modular powers in all codimensions.

More generally, [finite_without_contraction](../ZilberPink/HeckeDivisorVertical.lean) proves that, apart from finitely many divisors, every such drop is contracted to a point by a three-slot projection of $Y$ whose image closure is an arithmetic curve of orbit dimension three. In particular, the nonarithmetic three-slot condition on $Y$ implies finiteness of **all** strict-drop divisors. The other coordinates can be constant.

A loss of two independent classes has a [three- or four-slot witness](../ZilberPink/DisjointCuspClass.lean). Off a proper exceptional set the projected divisor has codimension at most one. In projected dimension at least two, the [geometric estimates](../ZilberPink/HeckeDivisorMatches.lean) include finiteness of simultaneously matched curves on a surface. The remaining projections contract the divisor to a point on a curve. The arithmetic case for ordinary powers is [equivalent](../ZilberPink/HeckeDivisorReduction.lean) to the two arithmetic curve tests above.
