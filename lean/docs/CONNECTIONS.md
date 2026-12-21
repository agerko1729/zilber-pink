# Arithmetic connections on covering curves

[TraceEvidenceDescent](../ZilberPink/TraceEvidenceDescent.lean) proves an implication from geometric pullbacks to the [ordinary conjugate trace test](MOTION.md). It is enough that the [remaining countable list](../ZilberPink/PermutedSpinCountable.lean) of primitive moving systems admit the presentations below. It is also enough to present their moving adjoints. In symbols,

$$
\texttt{GeometricTest}\ \Longrightarrow\ \texttt{IntegralConjugateTraces}\
\Longrightarrow\ (\texttt{AnalyticZilberPink}\ \Longleftrightarrow\ \texttt{RationalPointTest}).
$$

**Existence of the required presentations in general, the universal trace assertion and the rational point test remain open.** The geometric implication has no assumption about the values of conjugate traces.

## What one presentation supplies

Choose one logarithmic realization $Y'=A(t)Y$ of an integral polarized variation on $\mathbb C\setminus P$, where the poles may be complex. Delete any finitely many additional points and take an irreducible [covering curve](../ZilberPink/AAGCurveDefs.lean) of the smaller punctured line. In this interface the projection is regular, surjective, finite-sheeted and locally has holomorphic inverse coordinates. It comes with a chart, affine equations and monic relations. Neither the curve nor the projection has to descend to $\overline{\mathbb Q}$.

* An [ambient flat matrix form](../ZilberPink/TraceEvidenceForm.lean) $C(z)(v)$ is linear in the velocity $v$. Its coefficients locally extend to fractions of polynomials over $\overline{\mathbb Q}$ without poles at $z$. Its curvature vanishes on pairs of tangent vectors cut out by the arithmetic equations of the locus. All components of the connection in the ambient directions are part of the data.
* A [horizontal summand](../ZilberPink/TraceEvidenceProjection.lean) gives a map $g$ from the covering curve into this locus and an inclusion matrix $K$, both regular over $\mathbb C$ in each coordinate. In local coordinates $t$ given by the projection, put $D=C(g)g'$. The equations are $K'=DK-KA$, $W'=AW-WD$ and $WK=1$. The retraction $W$ need only be horizontal. No Betti lattice or Hodge filtration on the ambient connection is required.

For every normalized realization of the original variation and every arithmetic conjugate of the equation, **the return matrix of every ordinary loop has integer trace**. No statement that its eigenvalues are integers is needed. The proof uses the following steps.

1. [Regular scalar functions](../ZilberPink/TraceEvidenceLift.lean) along the local inverse have a holomorphic germ and a polynomial graph relation over $\mathbb C$. The image of the covering curve in the product of the coordinate lines has algebraic dimension at most one. For such a germ $f$ and a field derivation $\delta$ over $\overline{\mathbb Q}$, the function $\dot f(t)=\delta(f(t))-\delta(t)f'(t)$ is [holomorphic and has the differentiated Taylor jets](../ZilberPink/TraceEvidenceBranch.lean). At zeros of the vertical derivative of the graph equation, use a sufficiently long finite jet to divide out its vanishing order. No continuity of the derivation is used.
2. [Flatness](../ZilberPink/TraceEvidenceCurvature.lean) implies that $C(g)\dot g$ solves the infinitesimal equation for $D$. [Projection](../ZilberPink/TraceEvidencePullback.lean) gives a solution $L$ of $L'=AL-LA+\dot A$. Explicitly,

   $$
   L=W\big(C(g)(\dot g)K-\dot K\big)
    = W\big(C(g)(\delta g)K-\delta K\big)-\delta(t)A(t).
   $$

   The second formula depends only on the values in that sheet. Averaging it over the [actual finite fibers](../ZilberPink/TraceEvidenceAverage.lean) gives a single-valued solution. The [infinitesimal criterion](../ZilberPink/SpinGlobalCriterion.lean) and [removal of additional deleted points](../ZilberPink/MotionRestrictionEquation.lean) give the claim.

This implication isolates de Rham data relevant to [the arithmetic realization in §7 of the manuscript](../../main.tex#L4499-L4522). A finite orbit of a dyadic character or an extension of a Betti variation to a complex total space alone does not supply the arithmetic ambient form, a regular inclusion and the horizontal splitting in this interface. The construction of those data from the comparison arguments of §§2–7 is unproved here.

## An integrated test without a global pullback

[TraceEvidenceCriterion](../ZilberPink/TraceEvidenceCriterion.lean) gives an alternative condition on the **original** equation. A [finite network](../ZilberPink/TraceEvidenceNet.lean) always exists, independent of $\delta$. Ordinary disks carrying fundamental matrices $U$ cover the images of a generating set of loops. Choose one algebraic point per disk and one per nonempty overlap. Join each disk point to the overlap points by straight segments $z(s)=a+s(b-a)$, $0\le s\le1$. For $B=\dot A$, [the moment on each segment](../ZilberPink/TraceEvidenceSegment.lean) is

$$
M_e=\int_0^1 (b-a)U(z(s))^{-1}B(z(s))U(z(s))\,ds.
$$

The linear operator on matrices assigned to the vertices is

$$
(\partial X)_e=U(b)^{-1}X_b U(b)-U(a)^{-1}X_a U(a).
$$

The [exact condition](../ZilberPink/TraceEvidenceMoments.lean) is $M\in\operatorname{im}\partial$, equivalently $\theta(M)=0$ for every linear functional with $\theta\partial=0$. One point per overlap suffices by uniqueness on the convex intersection. The local solutions along the generators then extend to the entire punctured plane.

A weaker measurement than pointwise control of lifted solutions suffices. For every precision and derivation, take any positive number of sheets at the vertices and any permutation along each edge. Choose matrix paths $H$ on the lifted real segments, continuous up to the endpoints and differentiable in the interior. The endpoints have to agree with the assigned vertex values under the permutations. Measure

$$
\int_0^1\big\|H'(s)-(b-a)(A(z(s))H(s)-H(s)A(z(s))+B(z(s)))\big\|\,ds.
$$

Require integrable defects and arbitrarily small **mean over the sheets** simultaneously for each edge. The number of sheets and the matrices can be unbounded. The permutations need not come from a common covering. [Variation of constants](../ZilberPink/TraceEvidenceDefect.lean) and a [uniform estimate](../ZilberPink/TraceEvidenceGrid.lean) control the signed endpoint errors in the fundamental frames. Their averages are exactly $\partial\overline X-M$. Closedness of the finite-dimensional image of $\partial$ supplies an exact solution. Even vanishing of these [signed mean errors](../ZilberPink/TraceEvidenceSheet.lean) in the limit suffices.

[Local arithmetic presentations](../ZilberPink/TraceEvidenceLocal.lean) along the edges, agreeing at vertices up to permutation, pass the test without a global covering curve. Conversely, if a normalized realization fails the ordinary conjugate trace test, on **every** such network for that realization some arithmetic velocity forces a positive lower bound on the largest mean integrated defect, uniformly in the degree and the choices of paths. Increasing the degree of an ordinary cover alone cannot make the error disappear. No estimate making the defect small for an arbitrary variation has been proved.
