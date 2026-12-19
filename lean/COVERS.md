# Finite covers of a punctured line

The classical results behind this section are the [Riemann existence theorem, SGA 1, Exposé XII, Théorème 5.1](https://arxiv.org/pdf/math/0206203#page=267) and invariance of the geometric fundamental group under extension of algebraically closed fields in characteristic zero. For the scope and earlier history of base change, see [Landesman, Theorem 1.1 and Remarks 1.3–1.5](https://arxiv.org/pdf/2005.09690#page=2). The Lean arguments below work directly with the project's [coordinate presentations](ZilberPink/AAGCurveDefs.lean). They do not formalize an equivalence of categories of schemes.

## Results

Let $P\subset\mathbb C$ be finite and let $\pi\colon X\to\mathbb C\setminus P$ be a topological covering with connected nonempty Hausdorff total space and one finite fiber. Lean proves the following assertions.

* [Complex realization](ZilberPink/RiemannModelExistence.lean) gives a smooth irreducible curve and a regular projection. A homeomorphism from $X$ to the classical points of the curve intertwines the projections everywhere.
* [Arithmetic realization](ZilberPink/RiemannArithmeticCurve.lean) applies if the punctures are algebraic. The projective curve model is stable under field automorphisms fixing $\overline{\mathbb Q}$. Its affine projection is specified by a polynomial with algebraic coefficients. The curve model is locally closed in projective space.
* [Maps between projected curves](ZilberPink/RiemannRegular.lean) are regular if they are continuous on the classical points and commute with projection. In particular any supplied smooth irreducible projected curve with algebraic punctures [has an isomorphic arithmetic model](ZilberPink/RiemannCurveChange.lean) over the line.

The algebraic coordinate ring of a projection is [finite over the localized line ring](ZilberPink/AAGCurveRing.lean). There is no bound here on the degree of a field of definition or on the height of the equations. In particular these results alone do not supply the small arithmetic covers used in [the comparison of traces](TRACE.md).

## Obtaining enough holomorphic functions

For a given point $x$ above $t$, the [interpolation theorem](ZilberPink/RiemannCoverSeparator.lean) constructs a holomorphic function on the cover with value one at $x$ and zero at the other points above $t$. Its absolute value at $y$ is at most
$$
C_x (1+|\pi(y)|)^{2+2|P|}.
$$

The degree of the cover need not be finite for this step. [Integration by parts](ZilberPink/RiemannCoverIsometry.lean) compares the two complex derivatives of compactly supported test functions. Applying the comparison also to the test multiplied by the line coordinate gives a local norm bound. [Hahn–Banach](ZilberPink/RiemannCoverDual.lean) and a [local Cauchy kernel](ZilberPink/RiemannCoverCauchy.lean) give a holomorphic function distinguishing the chosen sheet. A [radius estimate](ZilberPink/RiemannCoverRadius.lean) controls its growth. Multiplication by the square of the puncture polynomial removes the growth at the finite ends.

For finite degree, [symmetric polynomial expressions](ZilberPink/RiemannModelSymmetry.lean) in the values over a fiber are holomorphic functions of the line parameter. The polynomial bound at infinity and boundedness at the finite ends make these expressions polynomials. A [discriminant](ZilberPink/RiemannModelDiscriminant.lean) shows that a coordinate separating one fiber separates all but finitely many. Adding a coordinate for each exceptional fiber gives a finite list such that **some one coordinate** separates each fiber.

The entire joint image is a principal open of an affine prime locus. To verify this, test a proposed tuple against [all polynomial functions](ZilberPink/RiemannModelPoints.lean) of the coordinates. A product of linear factors, one for each actual point of a fiber, excludes a tuple assembled from different points. [Properness](ZilberPink/RiemannModelTopology.lean) recovers the topology. [Local graphs and monic equations](ZilberPink/RiemannModelCurve.lean) supply a smooth finite projection.

## Moving the equations

Enumerate the $d$ distinct rows of coordinate values at $t$ by $v_i$. For each column $k$ store the following [symmetric expressions](ZilberPink/RiemannMomentLaws.lean) as polynomials of $t,w$.
$$
Q_k=\prod_i (w-v_{ik}),\qquad
D_k=\partial_w Q_k,\qquad
U_{kj}=\sum_i v_{ij}\prod_{h\ne i}(w-v_{hk}).
$$

A [valid coefficient vector](ZilberPink/RiemannMomentArray.lean) admits such rows at **every** $t$ outside $P$, with at least one column taking distinct values. The row ordering and the separating column can vary. The joint fiber is exactly the set of points $x$ satisfying $Q_k(t,x_k)=0$ and $x_j D_k(t,x_k)=U_{kj}(t,x_k)$ for all $k,j$. At a simple root, $D_k$ is nonzero. The [analytic implicit function theorem and the ratios $U_{kj}/D_k$](ZilberPink/RiemannMomentBranch.lean) give a local graph in the coefficients and the line parameter simultaneously. Constant fiber size $d$ gives a [covering of the product](ZilberPink/RiemannMomentCover.lean).

The valid vectors form a [constructible set](ZilberPink/RiemannMomentConstructible.lean) by projection and complement, with no assumption on the punctures. For algebraic punctures that set is invariant under automorphisms over $\overline{\mathbb Q}$. Every point in it can be [joined to an algebraic tuple](ZilberPink/RiemannArithmeticPath.lean) inside the set. [Lifting this path](ZilberPink/RiemannMomentPath.lean) over the whole line identifies the two covers. The new coordinates pull back to holomorphic functions with [polynomial growth](ZilberPink/RiemannMomentGrowth.lean), so the first construction applies again.

For regularity of a continuous map, choose a polynomial in the source coordinates separating the point of interest from the rest of its fiber. Use that polynomial and one pulled-back target coordinate as the two columns in the interpolation formula. The denominator is nonzero [at the chosen point](ZilberPink/RiemannInterpolationRatio.lean). The cross-multiplied identity holds on the entire source and gives the required regular expressions on a Zariski open neighborhood.

## The pointed Galois action

Write $U=\mathbb C\setminus P$.

Coordinate conjugation gives a bijection on points. No continuity of the field automorphism is used. [Conjugation of an over-base map](ZilberPink/RiemannArithmeticMap.lean) preserves continuity because polynomial equations characterize its graph and the sheets are locally finite. For arithmetic presentations with connected source, every continuous over-base map has a [graph cut out by finitely many algebraic-coefficient polynomials](ZilberPink/RiemannArithmeticEquivariant.lean) over $U$.

Fix $z\in U$. Write $W=\pi_1(U,z)$ and $\widehat W$ for its profinite completion. The [normal cover construction](ZilberPink/RiemannArithmeticRealize.lean) realizes every finite quotient $W/N$ for a finite-index normal subgroup $N$. For any complex field automorphism $\sigma$ fixing $z$ and preserving $P$ setwise, and any $a\in\widehat W$, there is a unique $b\in\widehat W$ such that

$
 e(\mathrm{turn}_M(a,u))=\mathrm{turn}_{M'}(b,e(u))
$

for every pair of conjugate presentations $M,M'$, the coordinate conjugation $e$, and every point $u$ above $z$. Here the turns are the continuous extensions of monodromy on those finite fibers. [Simultaneous realization](ZilberPink/RiemannArithmeticSimultaneous.lean) handles any finite list of such conditions by a single ordinary loop. Compactness and separation by finite quotients give the [action by continuous group automorphisms](ZilberPink/RiemannArithmeticProfinite.lean).

When $P$ and $z$ are algebraic, the acting [Galois subgroup](ZilberPink/RiemannArithmeticKrull.lean) consists exactly of the elements of $\mathrm{Gal}(\overline{\mathbb Q}/\mathbb Q)$ fixing $z$ and preserving $P$ setwise. It is open and has finite index. For a connected arithmetic presentation, [finitely many algebraic numbers](ZilberPink/RiemannArithmeticField.lean) suffice to specify its equations and the entire marked fiber. This yields independence of the extension to $\mathbb C$ and [joint continuity](ZilberPink/RiemannArithmeticGalois.lean) of the resulting Galois action for the Krull and profinite topologies.

For an arithmetic curve projection with algebraic marked point, the map from its own completed loop group into $\widehat W$ is [injective with open image](ZilberPink/RiemannArithmeticParameter.lean). The subgroup preserving this image is open and has finite index in the pointed Galois group. Its [restricted action](ZilberPink/RiemannArithmeticProjection.lean) on the curve's completed loop group is jointly continuous and uniquely determined by commutation with the projection. This subgroup contains all automorphisms admitting an extension that [preserves the given coordinate presentation and marked point](ZilberPink/RiemannArithmeticMarkedCurve.lean). The two subgroups need not be identified to define the restricted action.

These constructions use the topological fundamental group and the coordinate models of planar covers. They leave the comparison of arithmetic substitutions with small integral Hodge traces to a separate argument. They do not identify a general scheme-theoretic étale fundamental group or establish a finite orbit for an arbitrary dyadic trace.

## Which arithmetic traces are controlled?

Fix the pointed arithmetic projection above and write $\Gamma$ for the open subgroup preserving the projected loop group. A polarizable integral variation $V$ gives integer matrices on ordinary loops. Their continuous extension to the completed group has entries in $\mathbb Z_2$. The [finite trace condition](ZilberPink/ArithmeticTraceCurve.lean) concerns the orbit under $\Gamma$ of the function taking the trace of these matrices in $\mathbb Q_2$. Orbit points are functions on the **entire profinite group**. The action is by substitution in the argument. It fixes the coefficients.

The [uniform field theorem](ZilberPink/ArithmeticTraceCurve.lean) gives, for every rank bound $R$, a finite normal extension $E/\mathbb Q$ in $\overline{\mathbb Q}$. Its fixing subgroup $U$ is contained in $\Gamma$. For every variation of rank at most $R$ on the smooth irreducible source, the trace has finite orbit **if and only if** it is invariant under $U$. In that case the orbit size is at most $[\Gamma:U]$. The choice of $E$ depends on the projection, point and rank bound. It requires no bound on the weight, polarization or matrix entries of $V$.

The [rank of the integral order](ZilberPink/ArithmeticTraceKernel.lean) generated by the loop matrices is at most $R^2$. For each possible rank $s$ up to this bound, consider substitutions on **all** continuous representations of the completed loop group in matrices of size $2s$ over $\mathbb Z/4$. Their common kernel is open by finite generation and continuity. [Finite orbit forces this kernel to fix the full trace](ZilberPink/ArithmeticTraceFixed.lean) by the [pointed coefficient argument](TRACE.md). The [Krull topology](ZilberPink/ArithmeticTraceField.lean) gives the field. Choosing coset representatives proves the converse and the [index bound](ZilberPink/ArithmeticTraceBound.lean).

The identification of the two presentations of the punctured line gives [equivariance](ZilberPink/ArithmeticLineAction.lean) of the projection on completed groups. [Finite orbit for the direct image implies finite orbit on the curve](ZilberPink/ArithmeticLineTransfer.lean). The proof pulls back the direct image, then uses semisimplicity and the inclusion of the marked sheet. The [rectangle criterion on the line](ZilberPink/ArithmeticLineRectangles.lean) supplies actual markings for the Galois action. Its comparison hypothesis is still open.

Finally, take the [semidirect product](ZilberPink/CurveSemidirectTopology.lean) of the completed loop group by $\Gamma$. The [two orbit tests agree](ZilberPink/CurveSemidirectOrbit.lean) since inner conjugations do not change the trace. On this split group, [existence of the geometric adjoint extension](ZilberPink/ArithmeticCurveAdjoint.lean) is equivalent to finite orbit for the **moving adjoint trace**. The extension lives on an open finite-index subgroup containing the geometric kernel. It is continuous, preserves a full dyadic lattice and has image in the Zariski closure of geometric monodromy. It is the unique bracket-preserving extension on the chosen subgroup. For the other requirements of §§4–5, including filtered descent, see [the realization guide](REALIZATION.md).
