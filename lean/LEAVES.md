# Constant monodromy on a family of punctured lines

Start with a polarizable integral variation on the complement of a finite set $P$ in the affine line. The set $P$ can contain transcendental numbers. Choose an algebraic point $x$ outside $P$. The underlying flat system has a normalized logarithmic realization on a split bundle on the sphere. Record its coefficients, ordered finite poles, a de Rham frame at $x$ corresponding to the Betti marking, and any extra complex numbers. Consider the germ of the set cut out by **all** polynomial relations over $\overline{\mathbb Q}$ of this tuple.

[`variation_leaves`](ZilberPink/InfinitesimalVariation.lean) constructs the realization, a regular analytic chart of this set, and a finite collection of based loops which still generate when the punctures move slightly. The central returns agree with integral Betti transport on **every** loop. Write $M$ for the holomorphic tuple of framed return matrices on the chosen loops. In local product coordinates the sets of constant $M$ are slices. For any tuple $f$ of regular functions over $\overline{\mathbb Q}$ of the ambient coordinates, Lean proves the following for all sufficiently nearby starting presentations $a$.

1. The germ of the image of $M=M(a)$ by $f$ is an embedded complex submanifold. There are independent coordinate functions among those of $f$, with regular lifts of their velocities in $\ker dM$. The dimension is constant.
2. **If the ambient tuple at $a$ is algebraic**, there are points $t$ arbitrarily near $a$ with $M(t)=M(a)$ and $f(t)$ [quantitatively separated](PARAMETERS.md) relative to the arithmetic Zariski closure of that projected level germ.

Here $a$ denotes a chart parameter. Algebraicity is required of the full presented tuple at $a$, including any frame coordinates. The [ambient approximation theorem](ZilberPink/InfinitesimalPacket.lean) finds algebraic tuples nearby without constraining their monodromy. It cannot by itself supply the hypothesis of part 2 on the original level. The main namespace for these statements is `ZilberPink.Fuchsian.Infinitesimal.Equations`.

## Scope in §6

This proves a local version of the tangent and projection arguments for the punctured sphere, with rational normalized residue eigenvalues in $[0,1)$. It also applies the separated-point theorem to the resulting levels. It does not identify the projected levels with the locus where the transported integral system supports polarized Hodge filtrations. No proof here supplies the countable cover of that locus, its analyticity or the required algebraic Hodge presentations. The manuscript uses [Esnault–Kerz, Theorem 5.11](https://arxiv.org/pdf/2408.13910v5#page=17) in discussing that different, Hodge-theoretic locus. The general theorem about families of projective curves is outside the present formalization.

## First-order framed monodromy on punctured planes

In [§6 of the manuscript](../main.tex), the paragraph “Tangent spaces at fixed framed monodromy” tests whether the differential of a finite tuple of monodromy matrices vanishes. Here the fiber is the affine line with a finite puncture set $P$ and an ordinary point $x$. Write $A$ for the coefficient in $U'=AU$, $B$ for its parameter derivative, and $E$ for the derivative of the initial frame times its inverse.

[Continuation](ZilberPink/FirstMonodromyGerms.lean) along a continuous path means that near each path parameter the values are restrictions of a local differential-equation solution. For holomorphic $A,B$ on the complement of $P$, [every path has a unique continuation](ZilberPink/FirstMonodromyJet.lean) of the pair
$$
U'=AU,\qquad V'=AV+BU,\qquad U(x)=1,\quad V(x)=E.
$$
The proof constructs a [covering space of germs](ZilberPink/FirstMonodromyPath.lean) from [fundamental frames and local primitives](ZilberPink/FirstMonodromyLocal.lean). The matrix $VU^{-1}$ solves $F'=AF-FA+B$. [The loop test](ZilberPink/FirstMonodromyCriterion.lean) requires $V_{\rm end}=E U_{\rm end}$ for every based loop. This is equivalent to a single-valued solution $F$ with $F(x)=E$.

For a holomorphic coefficient family $A(s,z)$ and an invertible initial frame $L(s)$, [the framed monodromy](ZilberPink/FirstMonodromyReturn.lean) is $L(s)^{-1}W_{\rm end}(s)$, where $W$ solves the equation with initial value $L(s)$. The definition assigns zero when no continuation exists. [Existence near any fixed compact path](ZilberPink/FirstMonodromyBranches.lean), uniqueness and [holomorphic dependence](ZilberPink/FirstMonodromyActual.lean) ensure that its germ is independent of choices. The proof uses [radial integration](ZilberPink/FirstMonodromyRadial.lean), [local continuation uniform in the parameter](ZilberPink/FirstMonodromyTransfer.lean) and [commutation of mixed derivatives](ZilberPink/FirstMonodromyMixed.lean). For one parameter, with $B=\partial_s A$ and $E=L'L^{-1}$, the derivative at the central parameter is
$$
L^{-1}(F_{\rm end}-E)W_{\rm end}.
$$
Thus the test detects vanishing of the derivative of the actual matrices in the given frame. There is no requirement that the monodromy or the coefficients be arithmetic.

For a normed complex parameter space [the differential kernel](ZilberPink/FirstMonodromyKernel.lean) of the tuple is characterized by the same single-valued equation with $B=d_sA(v)$ and $E=dL(v)L^{-1}$. [A finite family of generating loops](ZilberPink/FirstMonodromyGenerators.lean) works independently of the rank or equations. With distinct labeled punctures, [small motions supported away from the loops](ZilberPink/FirstMonodromySlide.lean) fix their images pointwise and [preserve generation](ZilberPink/FirstMonodromyPreserve.lean). Thus [the same tuple tests every nearby fiber](ZilberPink/FirstMonodromyMoving.lean).

The [moving-mark result](ZilberPink/FirstMonodromyMarked.lean) also allows the point to move to $x+e(s)$ with $e=0$ initially. Translate the original paths by $e(s)$ and shift the punctures in the opposite direction to choose a common family of tests. The [return matrices coincide](ZilberPink/FirstMonodromyShift.lean) with those of the translated paths in the original fibers. In the original coordinates the [initial condition](ZilberPink/FirstMonodromyMark.lean) becomes
$$
F(x+e(s))=dL(v)L^{-1}-de(v)A(s,x+e(s)).
$$
The forcing term is still $d_s A(v)$ taken at fixed space coordinate. The derivative of the moving spatial coordinate is absorbed by [subtracting $de(v)A$ from the solution](ZilberPink/FirstMonodromyTranslate.lean).

For a realization of a variation, [the return matrix equals Betti monodromy](ZilberPink/FirstMonodromyBetti.lean) when the initial frame is the comparison matrix at the basepoint. There is also an [exact comparison test](ZilberPink/FirstMonodromyComparison.lean) for two holomorphic systems of the same rank on the same punctured line. Given invertible initial frames $L,N$, a matrix $M$ intertwines the framed returns on a generating set if and only if there is a single-valued $F$ with $F'=BF-FA$ and $F(x)=NML^{-1}$. This follows by [continuing the comparison](ZilberPink/FirstMonodromyComparisonChart.lean) as $VMU^{-1}$, where $U,V$ solve the two systems with initial frames $L,N$. For $M=1$ the comparison is invertible throughout the complement. With [logarithmic ends](ZilberPink/ACXEnds.lean) for both systems, $F$ and its inverse have rational entries regular off $P$. This test does not require compatibility of the comparison with a filtration or a bracket and does not imply either one.

These results cover systems given by matrices in an affine coordinate. [Polynomial tests](ZilberPink/InfinitesimalMonodromy.lean) require separate assumptions on the rational form and normalized splitting of the connection. The analytic proof does not construct a presentation stratum, an arithmetic frame, or a monodromy comparison for general families of curves.

## Polynomial equations for the derivative

Let $\Delta(z)=\prod_{p\in P}(z-p)$, $\ell=\# P$ and $d_i$ the splitting degrees. Use $A=N/\Delta$ and $B=H/\Delta^2$, with nonzero numerator entries of degrees at most $\ell-1+d_i-d_j$ and $2\ell-1+d_i-d_j$, respectively. For a parameter velocity, $H=\Delta\dot N-\dot\Delta N$. The coefficient $A$ has normalized residues including at infinity.

A [single-valued infinitesimal solution](ZilberPink/InfinitesimalBound.lean) is $F=Q/\Delta$, with each nonzero $Q_{ij}$ of degree at most $\ell+d_i-d_j$. Radial estimates give finite pole order. The leading term of a pole of order greater than one would give a nonzero integral difference of residue eigenvalues. In the split frame at infinity even a simple pole is excluded. The bounds also force vanishing in entries with negative degree limit.

With $F(x)=E$, the necessary and sufficient [linear system](ZilberPink/InfinitesimalFramed.lean) is
$$
\Delta Q'-\Delta' Q-(NQ-QN)=H,\qquad Q(x)=\Delta(x)E.
$$
A solution is unique and is [algebraic for algebraic data](ZilberPink/InfinitesimalArithmetic.lean). Uniqueness of the homogeneous problem implies independence of the columns of the coefficient matrix $D$. For right side $y$, [elimination](ZilberPink/InfinitesimalElimination.lean) tests
$$
\det(D_s)y=D\,\operatorname{adj}(D_s)y_s
$$
for all selections $s$ of a square block of rows. A nonsingular choice exists. The resulting [matrix of integer polynomials](ZilberPink/InfinitesimalIntegral.lean) uses entries of the inverse initial frame as coefficients and velocities of the original frame as tangent variables.

## From kernels to leaves

[The chart theorem](ZilberPink/InfinitesimalArithmeticChart.lean) propagates the denominator identity and rational residue characteristic polynomials, on the open set of distinct poles and invertible frames. The chart Jacobian is regular in its ambient coordinates. Hence rank can only decrease by specialization. A [nonzero minor](ZilberPink/ArithmeticKernel.lean) prevents that decrease locally. The kernel has a [regular projector](ZilberPink/ArithmeticProjector.lean). Applying the rank argument to the projected columns gives [regular lifts](ZilberPink/ArithmeticProjection.lean) of selected velocities.

[Constant rank with a prescribed projection](ZilberPink/ConstantRankImage.lean) gives a slice for the projected image. Taking the whole tuple as projection gives an immersed parametrization of the level with an [arithmetic tangent frame](ZilberPink/InfinitesimalTangentFrame.lean). Recovery of every nearby point on that level gives [equality of the two arithmetic closures](ZilberPink/InfinitesimalLevelClosure.lean) used in [the separation result](ZilberPink/InfinitesimalSeparation.lean). The choice of loops is independent of the projection. The neighborhood can depend on the projection.
