# Conjugate traces on a complex punctured line

Ordinary conjugate traces come from analytic continuation **after** conjugating the coefficients of the differential equation. One automorphism of $\mathbb C$ fixing $\overline{\mathbb Q}$ pointwise acts simultaneously on the coefficients and the punctures. Integrality means that all return **traces** lie in $\mathbb Z$. The return matrices in the identity frame are not asserted to have integer entries. The universal integrality assertion is open. This page gives the proved cases and sharper tests for the [conditional Zilber–Pink deduction](CERTIFICATES.md).

## Ordinary conjugate traces in rank three

For an integral polarized variation of any weight on a complex affine line minus finitely many points, [SpinJetThree](../ZilberPink/SpinJetThree.lean) proves integrality of all ordinary conjugate return traces if the lattice rank is at most three. The theorem applies to any logarithmic realization. The automorphism fixes the algebraic numbers, the punctures move with it, and the loops range over all ordinary loops at every mark on the conjugate line. There are no conditions on square classes, rational isotropy of the polarization, irreducibility or the location of the punctures. A moving loop realization exists in these ranks. [SpinJetReduction](../ZilberPink/SpinJetReduction.lean) gives the trace result for **any lattice rank** when the dimension of algebraic monodromy is at most five.

The proof uses the algebraicity of special subvarieties on smooth bases and does not need a comparison with the Legendre family. For positive period dimension in rank three, a Tate shift gives three lines with indices $-1,0,1$. In a local flat basis, the highest line traces the null conic of the polarization. Outside isolated critical points it has an analytic local inverse. For any rational isometry $R$ sufficiently near the identity, composition with the projective action of $R$ gives a holomorphic map $f$ between small disks. The highest line determines the splitting, so each pair $(t,f(t))$ has matching Hodge tori. A [countable cover by proper algebraic subsets](../ZilberPink/GradingMatchCover.lean) of the self-matches gives a [polynomial relation](../ZilberPink/SpinInnerGraph.lean) $p(t,f(t))=0$ whose derivative in the second variable is generically nonzero. The coefficients of $p$ may be complex.

For a field derivation $\delta$ over the algebraic numbers, put $\dot A(t)=\delta(A(t))-(\delta t)A'(t)$. Take a local solution $B$ of $B'=AB-BA+\dot A$ and a fundamental matrix $F$ for the adapted equation. The discrepancy $D(t)=F(t)^{-1}(\dot F(t)-B(t)F(t))$ may be discontinuous. At each center $x$, [the differentiated jets](../ZilberPink/SpinJetSolution.lean) of $F$ are represented by the analytic function $BF+FD(x)$. The [implicit jet calculation](../ZilberPink/SpinJetImplicit.lean) uses arbitrary finite orders, eliminating the variation of $f$ between the polynomial relation and the vanishing entries outside the highest line in one column of $F(f(t)) R F(t)^{-1}$. It allows zeros of the partial derivative at individual centers. Analytic continuation and the scalar stabilizer of a moving family of conic lines show that [$D(f(t))R-RD(t)$ is constant modulo scalar multiples of $R$](../ZilberPink/SpinJetCoherent.lean). The proof never exchanges a field derivation with an analytic limit.

[Nine rational isometries](../ZilberPink/SpinRotateBasis.lean) spanning the matrix algebra have nearby fixed lines for the short products used in the proof. The fixed points can differ for every product. After trace normalization, the variations of pair and triple traces vanish. They give an [inner derivation](../ZilberPink/SpinInner.lean), hence a [common correction](../ZilberPink/SpinPinNeutral.lean) for the nearby rational isometries. The [corrected local solutions](../ZilberPink/SpinJetCanonical.lean) agree modulo scalars under a change of marking. The [flat form](../ZilberPink/SpinGlobalForm.lean) gives a global trace primitive, and [analytic continuation at ordinary critical points](../ZilberPink/SpinGlobalRemoval.lean) finishes the gluing. The [local correction criterion](../ZilberPink/SpinGlobalCriterion.lean) works in every rank.

[SpinJetResidual](../ZilberPink/SpinJetResidual.lean) restricts the finite lists of rationally irreducible moving systems to **rank six or at least eight**. The normalized equation certificates on these lists are equivalent to the universal ordinary trace condition. The corresponding restrictions on the countable collections of integer relation ideals and of patterns over arithmetic closures give equivalent tests. Under any of these hypotheses the analytic conjecture is equivalent to the rational point test. Passing all remaining tests and establishing the rational point test are still required for that approach. The ordinary trace result does not identify analytic continuation with Galois substitution on profinite loops. There is a [separate proof of finite dyadic orbit](#dyadic-orbits-on-a-fixed-complex-line) for all variations of rank at most three on a fixed complex punctured line. The use of a one-dimensional conic on which the period germ is locally open is important. In particular a general curve in a product of two conics need not have this property for rational actions on the product.

## Fields of definition of special points in rank three

On a complex affine line minus algebraic punctures, **every special subvariety of every polarized integral variation of rank at most three is defined over the algebraic numbers**. This includes all weights. The variation itself comes with no arithmetic presentation. [SpinFieldThree](../ZilberPink/SpinFieldThree.lean) and [SpinFieldLowRank](../ZilberPink/SpinFieldLowRank.lean) give the results. The latter also proves arithmeticity for the moving adjoint if the algebraic monodromy Lie algebra has dimension at most five. Transferring this to arbitrary lattice rank uses the additional hypothesis that the original period dimension equals its generic Hodge orbit dimension. Fixed factors can matter without this hypothesis. [The numerical atypical locus in rank at most three](../ZilberPink/LowRank.lean) is already empty on a punctured line. Arithmeticity here concerns special subvarieties including typical ones. There can be infinitely many such points.

For positive period dimension in rank three, a Tate shift gives indices $-1,0,1$ and weight zero. [The shift preserves orbit dimensions](../ZilberPink/SpinFullShift.lean). On a curve a point is special precisely when its orbit dimension drops from one to zero. [The Lie algebra of algebraic monodromy in the shifted system](../ZilberPink/SpinFullMonodromy.lean) equals the generic Hodge Lie algebra. It has dimension at least three, and the latter has dimension at most three by skew symmetry. [Ordinary trace integrality](#ordinary-conjugate-traces-in-rank-three) and [filtered descent](../ZilberPink/HiggsScalarFiltered.lean) now give a filtration-adapted equation $F'=AF$ over the algebraic numbers.

For a polarized weight-zero ternary point with indices $-1,0,1$ and Mumford–Tate flag orbit dimension zero, [SpinPointRotation](../ZilberPink/SpinPointRotation.lean) gives a rational isometry arbitrarily close to the identity for which the $1$ piece is a one-dimensional eigenspace. The skew matrices commuting with the grading form a single line. Every field conjugate of the grading lies in the point Lie algebra. The grading commutator has rank twice the flag orbit dimension, so all these conjugates belong to that line. Dividing the grading by a nonzero entry gives a rational matrix. The Cayley transform of a sufficiently small nonzero rational multiple gives the isometry. This argument uses no arithmetic assumption on the parameter and no integrality of the chosen isometry.

Write $v(t)=F(t)^{-1}e_j$ for a generator of the highest line. At a [critical parameter](../ZilberPink/SpinFieldCritical.lean) all off-diagonal entries of the $j$th column of $A$ vanish. If the parameter were transcendental these entries would vanish identically, making the highest line stationary everywhere.

At any remaining transcendental parameter $x$, take any field derivation $\delta$ over $\overline{\mathbb Q}$. The [gluing argument](../ZilberPink/SpinFieldGlobal.lean) retains the canonical local correction $G$ up to scalars. Its global correction is horizontal since $A$ has zero coefficient variation. Full monodromy then implies that $F^{-1}GF$ preserves the highest line at $x$. With $D$ the discrepancy, [the pointwise identity](../ZilberPink/SpinFieldFrame.lean) becomes

$$
(\delta x)v'(x)=\delta(v(x))+D(x)v(x)+c\,v(x).
$$

Choose the rational rotation above sufficiently close to the identity. Its eigenvalue on $v(x)$ is algebraic. Hence $\delta(v(x))$ belongs to the same eigenline. Local compatibility at $(x,x)$ makes $D(x)$ commute with the rotation, since the scalar ambiguity in the commutator vanishes by taking a trace. Thus the whole right side belongs to the highest line. Its motion forces $\delta x=0$. [Varying the derivation](../ZilberPink/SpinFieldPoint.lean) gives the contradiction. This argument supplies no bound for the height or degree of $x$.

### Joint orbits of ternary factors

Take two polarized weight-zero ternary Hodge structures with rational forms $Q,S$. Assume that each has [shape](../ZilberPink/SpinGraphShape.lean) $(-1,0,1)$ up to reordering and that each point orbit has dimension one. In [SpinJointRank](../ZilberPink/SpinJointRank.lean), `Joint.rank_one_iff` and `Joint.rank_two_iff` give a dichotomy for the orbit of their direct sum. Its dimension is one if a rational similitude takes the first highest line onto the second, and two otherwise. [SpinJointRay](../ZilberPink/SpinJointRay.lean) tests the same criterion on any prescribed nonzero generators of the two lines. The similitude is a rational change of basis. Integrality of its matrix is not required.

The [cross product](../ZilberPink/SpinJointAction.lean) identifies the standard ternary representation with the [full Lie algebra of infinitesimal isometries](../ZilberPink/SpinJointLie.lean). When the joint rank is one, the [kernel of projection to the first factor](../ZilberPink/SpinJointAxis.lean) vanishes. Both projections are surjective. The resulting [Lie graph](../ZilberPink/SpinJointGraph.lean) produces a rational matrix $E$ intertwining the two gradings. The [volume calculation](../ZilberPink/SpinJointVolume.lean) and [positivity](../ZilberPink/SpinJointLines.lean) give

$$
E^t S E = d Q,\qquad d=\det E=\det S/\det Q>0.
$$

This particular normalization also identifies every Hodge piece. When the forms agree it gives a determinant-one isometry. For different forms [SpinJointScale](../ZilberPink/SpinJointScale.lean) proves that a rational isometry matching the lines exists exactly when the joint rank is one and the determinant ratio is a rational square. The dichotomy alone gives no arithmetic or finiteness conclusion about the parameters at which the lines match.

### Matching at a transcendental parameter

[SpinCrossMatch](../ZilberPink/SpinCrossMatch.lean) compares canonical infinitesimal corrections at regular moving parameters of **two** weight-zero ternary systems. The punctures, rational polarizations, ordering of the Hodge indices and connections may differ. The hypotheses include a rational change of basis $R$ identifying the two highest lines and scaling the polarization by a common nonzero factor. For any field derivation, write $D(x)$ and $E(y)$ for the two discrepancies in the flat markings. Then $E(y)R-RD(x)$ is a scalar multiple of $R$. Removing the scalar traces gives exact intertwining.

The local inverse on the target conic gives a matching graph through the two points. The mixed pair cannot have maximal Mumford–Tate Lie dimension on the product because the source period moves. The countable algebraic cover of this exceptional locus yields a polynomial relation with **complex** coefficients. [SpinCrossBridge](../ZilberPink/SpinCrossBridge.lean) compares arithmetic jets using that relation. It gives projective constancy of the discrepancy difference along the graph. Conjugation by $R$ transports the local isometries and the neutrality condition from the target. A constant neutral matrix on a moving conic must be scalar. This comparison needs no algebraicity of the punctures or of the connection coefficients. It presupposes unramified motion on both sides.

For algebraic punctures choose arithmetic adapted equations. If one parameter of the matching is algebraic, [the other is algebraic](../ZilberPink/SpinFieldParallel.lean). Indeed, every derivation fixing the algebraic numbers kills the first parameter. The comparison of the two discrepancies gives a scalar multiple of the second highest vector as the only possible variation of the second ray. Its projective derivative is nonzero, so the derivation kills the second parameter too.

The [analytic branch through a match](../ZilberPink/SpinFieldGerm.lean) lies locally on a single proper special subvariety of the product. This is a consequence of the countable algebraic cover and the identity theorem. [Infinitely many arithmetic points](../ZilberPink/SpinFieldCurve.lean) force this curve to be defined over the algebraic numbers. On the same punctured line, a [transcendental point on the diagonal](../ZilberPink/SpinFieldDiagonal.lean) has infinite orbit under field automorphisms fixing the algebraic numbers. If the curve contains such a point it lies entirely on the diagonal. The [matching then persists](../ZilberPink/SpinFieldPersist.lean). Both ranks are one at any transcendental point. A strict joint drop there would give a matching, contradicting the [presence of nearby points of maximal joint rank](../ZilberPink/SpinFieldSum.lean).

## From punctured lines to special divisors

[`AffinePrincipal.arithmetic_specials_low_rank`](../ZilberPink/SpinSliceThree.lean)
proves that every special subvariety for an integral polarized variation
of rank at most three on an arithmetic principal open in any affine
space is defined over the algebraic numbers. The weight is arbitrary.
The only field hypothesis is on the coefficients of the nonzero
polynomial defining the principal open. The codimension inequality and
the bound of one on orbit dimension make each proper special subvariety
a divisor.

The [transfer for divisors](../ZilberPink/SpinSliceTransfer.lean) works in
every rank. It assumes arithmeticity of special points for regular
pullbacks to lines with algebraic punctures. It suffices to test
pullbacks on which each member of a specified finite family of moving
variations still has positive period dimension.

* At an immersed point of the divisor in any given nonempty Zariski
  open, choose an algebraic point off the translated tangent space.
  The [radial map](../ZilberPink/SpinSliceCone.lean) through the first
  point has surjective derivative. Its image contains an open ball,
  so the [second endpoint](../ZilberPink/SpinSliceChord.lean) can be
  algebraic and avoid a prescribed proper Zariski closed set. The
  resulting line meets the given open of the divisor. Deleting the
  roots of the restricted defining equation gives a regular map from
  a punctured affine line.
* The [transported group locus](../ZilberPink/SpinSliceDrop.lean) of a
  maximal point of the proper special subvariety is closed and proper.
  A line that leaves this locus has a special point at every intersection
  with the subvariety. Otherwise the intersection point would have
  maximal group dimension on the line and the entire line would belong
  to the transported locus. Avoiding the [period fibers](../ZilberPink/SpinSliceMotion.lean)
  of the first endpoint for the auxiliary systems keeps each moving.
* Arithmeticity on the test lines gives a Zariski dense set of
  algebraic points in the divisor. Arithmeticity of its closure
  follows. For rank at most three the
  [punctured-line theorem](../ZilberPink/SpinFieldLowRank.lean) supplies
  the test without auxiliary systems.

This transfer alone gives no arithmeticity of special subvarieties
of codimension greater than one in higher rank.

### Arithmetic special subvarieties in small moving factors

Let $B$ be the complement in affine $d$-space of the zero set of a nonzero polynomial with algebraic coefficients. Take a finite list of polarized integral variations on $B$ of a common weight. If every factor has lattice rank at most three and positive period dimension, every special subvariety of the sum is defined over the algebraic numbers. This also holds for any variation locally represented by that sum. The source and target weights may differ. See [SpinSweepPrincipal](../ZilberPink/SpinSweepPrincipal.lean), in particular `principal_specials` and `principal_represented_specials`.

For a pair of weight-zero ternary factors, [SpinSweepSlices](../ZilberPink/SpinSweepSlices.lean) uses [transverse lines](../ZilberPink/SpinSliceTransfer.lean) preserving both movements and the [arithmeticity theorem on a punctured line](../ZilberPink/SpinFieldPair.lean) to handle special divisors. In [higher codimension](../ZilberPink/SpinSweepDivisors.lean) both individual orbit dimensions vanish on the special subvariety. They still vanish on its arithmetic envelope, by [arithmeticity for each factor](../ZilberPink/SpinSliceThree.lean). Specialness forces equality with the envelope. [PairDropField](../ZilberPink/PairDropField.lean) extends arithmeticity from pairs to lists. [SpinSweepFactors](../ZilberPink/SpinSweepFactors.lean) replaces each small moving variation by its ternary adjoint while preserving the orbit dimensions in simultaneous sums.

A second result permits period-zero factors of unrestricted rank and gives a weaker size condition on the moving factors. For each positive-period factor it suffices that its algebraic monodromy Lie algebra have dimension at most five at some mark. [SpinSweepSplit](../ZilberPink/SpinSweepSplit.lean) separates the moving ternary systems from a period-zero part. [SpinSweepRanks](../ZilberPink/SpinSweepRanks.lean) bounds the orbit losses of a represented weight-zero target with full monodromy Lie algebra by those of the moving list. [SpinSweepLists](../ZilberPink/SpinSweepLists.lean) gives arithmetic special subvarieties for this target, for the moving adjoint of any represented target, and for any represented target whose period dimension fills its orbit dimension. No arithmeticity is asserted for a general target retaining arbitrary constant periods.

For any of these arithmeticity conclusions, the excess on a point's own arithmetic envelope equals minus the dimension of that envelope. Thus simultaneous excess on a subvariety and the point's envelope cannot be positive. This does not give nondensity of excess measured on an arithmetic input alone. [SpinSweepProduct](../ZilberPink/SpinSweepProduct.lean) and [SpinSweepExternal](../ZilberPink/SpinSweepExternal.lean) extend the arithmeticity result to lists of equivariant regular pullbacks to a stable base from different arithmetic principal opens. Each source factor must have rank at most three and positive period dimension on its original base. [SpinSweepSquare](../ZilberPink/SpinSweepSquare.lean) includes external squares and all powers with a stable parameter model. Finiteness of the arithmetic competitors remains a separate question.

## Ordinary conjugate spectra for permuted three-dimensional ideals

Let $V$ be a polarizable integral variation on the complex line minus a finite set $P$. Choose a moving adjoint system $D$ at a base point. Its rank $s$ is the dimension of the Lie algebra of algebraic monodromy. There is no bound on the rank or weight of $V$.

* If $s=6$ and **one** simple ideal of the complex monodromy Lie algebra is defined over $\mathbb Q$, [PermutedSpinSix](../ZilberPink/PermutedSpinSix.lean) proves ordinary integral conjugate spectra for any logarithmic realization of $V$, a moving loop realization, and arithmetic connection descent when the punctures are algebraic. The other ideal is the Killing orthogonal complement. Monodromy may exchange the two. Neither ideal needs a split Lie algebra structure over $\mathbb Q$.
* In any dimension the same ordinary spectral conclusion holds if **every** simple ideal has dimension three and is defined over $\mathbb Q$. Here `Defined` tests invariance of its complex coordinate space under all field automorphisms of $\mathbb C$. [PermutedSpinSystem](../ZilberPink/PermutedSpinSystem.lean) constructs the blocks. In [PermutedSpinPrimitive](../ZilberPink/PermutedSpinPrimitive.lean), if the moving monodromy representation is rationally irreducible, **one** such ideal suffices. Its monodromy translates span the moving system, and every simple ideal is one of those translates. `omits_primitive` also applies when $V$ is rationally irreducible and has the same loop traces as its moving adjoint.
* Without irreducibility, [PermutedSpinInduction](../ZilberPink/PermutedSpinInduction.lean) proves the one-ideal conclusion assuming the bounded primitive tests through dimension $s-3$ on the same punctured plane. A proper rational adjoint partition gives two systems of positive monodromy dimension adding up to $s$, each of dimension at least three.

### Comparing one ideal at a time

A rational ideal in the moving adjoint cannot have constant Hodge filtration. [PermutedIdealLive](../ZilberPink/PermutedIdealLive.lean) supplies a moving isotropic line in each ternary block away from isolated parameters. A rational isometry matching a line at $t$ with the line at $f(t)$ gives a rational Hodge map on the whole system by projection to that ideal, the isometry, and inclusion. This map kills the other ideals. There is no matching assumption on their periods.

If the pair of parameters had maximal Mumford–Tate Lie dimension in the square, the intertwining relation would persist with the parameters varying independently. Fixing the second parameter would contradict movement of the first line. The graph therefore lies in a countable union of proper algebraic loci. Its germ satisfies a nonzero polynomial equation with generically nonzero partial derivative in the second variable. The equation may have complex coefficients. See [PermutedSpinJoint](../ZilberPink/PermutedSpinJoint.lean) and [PermutedSpinGraph](../ZilberPink/PermutedSpinGraph.lean).

[PermutedSpinBridge](../ZilberPink/PermutedSpinBridge.lean) compares arithmetic variations of the filtration equations along that algebraic graph even for a singular intertwiner. Rational rotations give a correction on each ternary block up to scalars. The flat Lie bracket supplies the crucial compatibility. [PermutedDerivBlock](../ZilberPink/PermutedDerivBlock.lean) shows that changes of the discrepancy are Lie derivations, which preserve all ideals and have trace zero on each. Subtracting the initial discrepancy and traceless block corrections gives a normalization unique on overlaps even when the markings permute the ideals. [PermutedSpinExistence](../ZilberPink/PermutedSpinExistence.lean) and [PermutedSpinMotion](../ZilberPink/PermutedSpinMotion.lean) apply the local correction criterion and transfer the result from the moving adjoint to the original system. No covering that labels the ideals is needed.

### Testing the field of definition in dimension six

[Complex conjugation fixes every simple ideal](../ZilberPink/PermutedBlocksReal.lean) in the moving Lie algebra. Distinct ideals commute. If conjugation moved one ideal, pairing a bracket originating there with the Weil transform of its conjugate would give zero by skew symmetry. Positivity and faithfulness of the adjoint would force the ideal to vanish.

In dimension six exactly two ideals occur as simple factors. Every field automorphism [preserves them or exchanges them](../ZilberPink/PermutedBlocksGalois.lean). The matrix $A$ acting by $1$ and $-1$ on them is real and each automorphism takes it to $A$ or $-A$. If the factors are not defined over $\mathbb Q$, choose an irrational entry $c$. All entries of $cA$ are rational and $d=c^2$ is a positive rational nonsquare. The [resulting multiplier](../ZilberPink/PermutedBlocksQuadratic.lean) has square $dI$. Conversely a multiplier excludes a rational simple ideal. Each endomorphism commuting with the adjoint [acts by a scalar on each simple ideal](../ZilberPink/PermutedCentroid.lean). On a rational ideal a rational endomorphism of this kind must act by a rational scalar.

Here is the [rational matrix test](../ZilberPink/PermutedCentroidLinear.lean) given the integral bracket in a moving marking.

1. Form the six integral matrices of the maps $v\mapsto [e_i,v]$.
2. Find any nonscalar rational matrix $B$ commuting with all six. Such a matrix exists.
3. Check whether $\det(B-q I)=0$ for some rational $q$.

The test succeeds exactly when the simple ideals are defined over $\mathbb Q$. Success gives the ordinary trace conclusion above. Failure identifies the real quadratic case and gives no evidence that the trace conclusion is false. The criterion uses rational entries only. Lean proves existence and correctness of the criterion. It does not implement a linear solver or rational root finder.

### Remaining certificates

[PermutedSpinTest](../ZilberPink/PermutedSpinTest.lean) further restricts the primitive cases of rank six or at least eight. For every moving adjoint choice at the mark, `Residual` requires the absence of a rational ternary ideal. In rank six it also requires a [Multiplier](../ZilberPink/PermutedBlocksQuadratic.lean), a rational matrix squaring to a positive rational nonsquare times the identity and commuting with adjoints and Hodge tori. A rational bracket automorphism can change its sign, so the two real embeddings may be exchanged. The multiplier describes remaining cases. Its existence does not settle their trace comparison.

[PermutedSpinCountable](../ZilberPink/PermutedSpinCountable.lean) proves that universal ordinary trace integrality is equivalent to testing the restricted finite lists at each pole set, or the corresponding countable integer codes, or the restricted pole cases. Failure of the certificate forces the restrictions **at the selected system**. This avoids any assumption that they persist upon specialization. Eligibility of a code still requires a genuine realization and is not claimed decidable. The residual certificates imply `AnalyticZilberPink ↔ RationalPointTest`. Neither general residual certificates nor `RationalPointTest` are proved here. The results concern ordinary spectra and do not identify the dyadic loop action.

## Rank at most two

[EllipticMotionConclusion](../ZilberPink/EllipticMotionConclusion.lean) proves the trace assertion for every integral variation of rank at most two on the complement of any finite set in the complex affine line. The equation may be any logarithmic realization. The weight and Hodge indices are unrestricted. The result gives a [moving loop realization](../ZilberPink/MRCover.lean) over a model stable under automorphisms fixing the algebraic numbers. It makes no claim of descent of the whole filtered integral system to that model.

Here are the main steps.

1. A [constant period](../ZilberPink/EllipticMotionZero.lean) gives a zero-dimensional monodromy Lie algebra, which settles this case in every rank. Positive period dimension in rank at most two forces rank two and adjacent Hodge indices. [Change the weight and the lattice](../ZilberPink/EllipticMotionPositive.lean) to obtain upper half-plane coordinates.
2. Use the nonconstant rational modular function $j(z)$ as a local coordinate. Choose a regular point $x$ with $j(x)$ algebraic and $j'(x)\ne 0$. The mark $x$ need not be algebraic. The [local Legendre frame](../ZilberPink/EllipticMotionLegendre.lean) centered at $j(x)$ has Taylor coefficients fixed by arithmetic automorphisms.
3. The [Taylor comparison](../ZilberPink/EllipticMotionPartner.lean) produces an invertible local solution for every conjugate equation at the conjugate mark. Its second row agrees projectively with the same nonconstant row germ in the conjugated modular coordinate. This uses the differential equation to compare Taylor coefficients. It requires no continuity of the field automorphism.
4. Delete the poles and critical points of the new coordinate. This [preserves the return spectrum](../ZilberPink/MotionRestrictionLoops.lean). Countable continuation of the row germ gives [countably many projective actions](../ZilberPink/EllipticMotionBranches.lean) for the return matrices over **all** conjugates. Two matrices with the same action differ by a scalar. Preservation of the conjugated flat form gives determinant squared one. In rank two the [scalar is a fourth root of unity](../ZilberPink/EllipticMotionFiber.lean).
5. [Countability of all ordinary traces](../ZilberPink/EllipticMotionCountable.lean) implies disk omission, hence integrality by [propagation on the arithmetic closure](MOTION.md#why-the-equivalences-hold).

## Higher ranks from matrix coefficients

[TensorMotionConclusion](../ZilberPink/TensorMotionConclusion.lean) applies to families of source systems of different weights, each passing the trace test. Suppose the target character on a subgroup of finite index belongs to the algebra generated over $\mathbb C$ by the source matrix entries and the entries of the inverses. The target then passes the test. This includes **virtual tensor subquotients** of rank-two systems, meaning tensor subquotients after restriction to a subgroup of finite index. Another sufficient condition uses the character evaluated on a fixed positive power of each group element.

An identity of this kind involves only finitely many sources. After a marked transport each source is conjugate to an integral representation. Finite generation of the fundamental group makes the set of such representations countable. [Partition the transports](../ZilberPink/TensorMotionPieces.lean) by the integral representations. On each piece the moved coefficients span a finite-dimensional space of functions on the group. [Joint algebraic monodromy](../ZilberPink/TensorMotionSystem.lean) transfers the power identity to the transported representations even when different slides would be needed to align the individual sources. A [common annihilating polynomial](../ZilberPink/PowerTraceTest.lean) then gives finitely many traces at each word on each piece. The resulting countability suffices.

## Countability of projective branches

Fix an analytic row of length two with nonzero value at an ordinary point.
Two rows [agree projectively](../ZilberPink/ProjectiveBranchesAgreement.lean)
when their cross product vanishes on a neighborhood. In a
[countable basis of open convex sets](../ZilberPink/ProjectiveBranchesPatches.lean)
the identity theorem forces agreement throughout each overlap and then
throughout the next set. Finite lists of basis elements therefore suffice
to name [all possible return germs](../ZilberPink/ProjectiveBranchesCountable.lean).
The proof uses local constancy of reachability along the path.

The same countable set works for [arbitrary analytic coordinate changes](../ZilberPink/ProjectiveBranchesCoordinate.lean)
with nonvanishing derivative. [Local fundamental matrices](../ZilberPink/ProjectiveBranchesFundamental.lean)
give the required continuation along any based loop of a rank-two equation.
If the initial second row agrees with the fixed germ in the chosen
coordinate, `ProjectiveBranches.countable_returns` in
[ProjectiveBranchesReturn](../ZilberPink/ProjectiveBranchesReturn.lean) gives
agreement between the fixed row multiplied on the right by the return
matrix and one of the countably many representatives. This controls
projective row germs. It places no bound on scalar multiples of the matrices.

## An arithmetic system with infinitely many characters under pure slides

The [Legendre pullback](../ZilberPink/BraidTwistPlane.lean) uses the polynomial
$t(5/2-t)$ on the plane minus $0,1/2,2,5/2$, marked at $1$.
[Polynomial pullback](../ZilberPink/BraidTwistArithmetic.lean) gives its
rank-two integral variation a logarithmic connection over the algebraic
numbers.

The [unit circle and a smaller circle](../ZilberPink/BraidTwistCircles.lean)
give loops $C,D$ around the left pair and around $1/2$, respectively.
[Reflection and a real path](../ZilberPink/BraidTwistMirror.lean) give a third
loop $E$ around $2$. [Chart transitions](../ZilberPink/BraidTwistCrossings.lean)
compute their ordinary return matrices. The [annular twist](../ZilberPink/BraidTwistMotion.lean)
fixes every puncture and the mark. Its [action](../ZilberPink/BraidTwistAction.lean)
fixes $C,E$ and takes $D$ to $CDC^{-1}$. After $2k$ iterations
the [trace](../ZilberPink/BraidTwistTrace.lean) on $DE$ is $2-64k^2$.

In [BraidTwistExample](../ZilberPink/BraidTwistExample.lean), every arithmetic
conjugate admits an ordinary comparison along a suitable slide, and the set
of characters over all conjugates and slides is countably infinite. This
disproves the implication from arithmeticity to finiteness under **all** pure
slides on the full ordered configuration space. It imposes no obstruction on
slides restricted to a smaller parameter space and makes no claim about the
profinite Galois orbit. Every ordering of these four punctures belongs to
the exceptional set in the four-dimensional configuration space. This is
distinct from exceptionality on every arithmetic envelope of the tuple.

## Pullbacks of ordinary conjugate trace tests

For a variation on a punctured affine line and a regular map from another such line, [`ScottMotion.omitsDisks_pullback`](../ZilberPink/SpectrumPullDescent.lean) passes the ordinary conjugate trace criterion to the pulled-back variation. For a nonconstant map, `omitsDisks_pullback_iff` gives the converse. Any ordinary marks may be used on the two lines. The map need not be surjective, unramified or defined over the algebraic numbers.

The normalized systems presenting the two variations can be chosen independently. In `Fuchsian.Infinitesimal.Equations.Filtered`, [`solvableTangents_pullback_iff`](../ZilberPink/SpectrumPullTangents.lean) asserts equivalence of the universal polynomial correction problem for these two presentations. Each bare denominator must be the product of the linear factors at the distinct finite punctures. This compares **solvability** for all arithmetic tangent directions. It gives no identification of the tangent spaces and does not assert either system is solvable.

Every regular map has a scalar representation as a ratio of polynomials, with the denominator nonzero off the deleted sites. The derivative of this rational expression commutes with coefficient conjugation at ordinary points. For each conjugate substitution, path continuation of the pulled-back equation agrees with continuation on the image path. Logarithmic frames persist at each end, including over poles of the substitution, by using the frame at infinity. Gauge comparison then applies even if the pulled-back equation in this frame is not normalized.

For the converse, each conjugate substitution is again dominant. Its image on fundamental groups has finite index. The trace moments of a positive power of a target loop therefore come from source loops. Algebraicity of these moments implies algebraicity of the trace of the loop itself. The resulting countability forces the ordinary integral-spectrum criterion by the established local-to-global trace argument. No claim about the dyadic trace orbit follows here.

For the tests ranging over **all** variations, `ScottMotion.OmissionTest.of_nonconstant` proves that the source test implies the target test.

## Trace integrality at separated parameters

In `ZilberPink.ScottMotion.SeparatedSpectrum`, [`integral_iff_separated`](../ZilberPink/SeparatedSpectrumTest.lean) splits the universal integral trace assertion into two open tests. One is `AlgebraicIsolatedPoles`. The second concerns normalized equations at quantitatively separated coefficient tuples. The systems in `Eligible` have weight zero, full monodromy Lie algebra, and lattice rank equal to monodromy dimension. Their finite punctures include 0, 1, and two algebraically independent numbers. The ordinary point is algebraic. Each normalized system has a genuine variation, distinct ordered poles and exactly the indicated polynomial denominator.

The tuple contains all entries of the unmarked universal data with no extra auxiliary coordinates. For some exponent depending on the tuple, each eventually large scale $k$ gives an absolute lower bound $\exp(-k^c)$ on every nontrivial arithmetic polynomial test. The degree, coefficient-field degree and normalized joint logarithmic height are at most $k$. A test is nontrivial when it does not vanish identically on the tuple’s algebraic closure over the algebraic numbers. The initial Betti comparison matrix need not satisfy any quantitative bound. `Eligible.ordered` transfers separation to the ordered punctures. `integral_iff_punctures` gives a variant testing all systems over such separated configurations.

In `exists_separated` a single automorphism fixing the algebraic numbers carries both the poles and all coefficients of one realized system to the new tuple. A common Betti level supplies the new polarized variation, preserves the algebraic monodromy and keeps the same ordinary point. Transport of universal integrality uses composition of coefficient automorphisms. No automorphism is applied to analytic limits or paths.

### Local scalar criteria

Each eligible tuple may use its own finite family of loops detecting the whole character in that rank. The readings are ordinary return traces of the coefficient equation in the identity frame. The loops can stay fixed geometrically as nearby poles move. The condition on a nearby tuple requires only quantitative separation on the original arithmetic closure. This makes it an actual simultaneous conjugate. It does **not** require a variation over the new coefficients. Assuming such realizability with integral monodromy would already imply the integrality being investigated.

In `integral_iff_local` the closure of nearby separated readings for each loop must fail to fill a disk about the central reading. In `integral_iff_real` they need only be real. Either version together with `AlgebraicIsolatedPoles` is equivalent to `TubeModel.IntegralConjugateTraces`.

### Algebraic coefficient samples

`integral_iff_algebraic_samples` asks for realness of the detecting traces only at nearby algebraic tuples satisfying all algebraic-coefficient relations of each eligible center. The algebraic specializations are dense, so continuity supplies realness throughout the local arithmetic closure.

Dropping the separation requirement on the **center** gives `integral_iff_samples`, which dispenses with the isolated-pole premise. `UniversalSampleTest` checks one chosen realization for each of the finitely many moving characters at each fixed normalized puncture set of transcendence degree at least two and rank. It tests only realness for finitely many ordinary loop traces at nearby algebraic specializations of the unmarked coefficients. The center may be transcendental. The sample equations need not come with variations. Realness here remains an open assertion. Density alone does not confer positivity, integrality or a Hodge structure on a specialization.

The global version uses one countable set `arithmeticValues` across all ranks and lines. Include the full spectra at algebraic coefficient tuples on smooth arithmetic models of the unmarked data of the indicated normalized equations. The complex center still has a polarized realization. No variation is required at the algebraic specializations. `countable_arithmeticValues` uses the countability of all finite algebraic tuples, ordinary marks in the natural numbers and finite generation of each ordinary fundamental group. The conditions selecting which models to include remain non-effective.

By [`integral_iff_arithmeticValues_real`](../ZilberPink/SeparatedSpectrumGlobal.lean), all conjugate traces are integral if and only if every element of this one set is real. By `integral_of_omission` it even suffices for its closure to contain no neighborhood of any integer. Countability does not imply this property of the closure.

### One-sided real increments

The central reading $m$ of each loop is an integer. `integral_iff_algebraic_interval` requires algebraicity only for nearby separated readings lying in the **open real interval** $(m,m+1)$. It imposes no degree or height estimate and makes no demand on nonreal readings. More generally, `integral_iff_interval` asks that the positive increments attainable near the tuple miss a set of positive Lebesgue outer measure in every sufficiently short initial interval. A countable set of possible readings in $(m,m+1)$ suffices.

For a scalar that varies along the arithmetic closure, a holomorphic arc through the center gives increment $z^n$ after reparametrization. Central separation supplies a lower bound for the value at zero of each nontrivial polynomial test on that arc. The sublevel disk estimates and Borel–Cantelli give separation at almost every small real argument. The power map sends null sets to null sets, so the possible positive increments contain almost every point of a short interval. Thus the one-sided test forces local constancy of each detecting trace. The spectrum propagation theorem extends the conclusion along the arithmetic model and to every ordinary mark.

`integral_iff_finite` reduces the one-sided test to one chosen eligible equation and ordinary point per representative, from a finite set of representatives at each fixed puncture set and rank. There is no uniform bound on the size of these lists or the number of puncture sets or ranks.

### Infinitesimal version

[`integral_iff_tangent`](../ZilberPink/SeparatedSpectrumTangents.lean) tests `SolvableTangents` at the same kind of line, rank and variation but only uses separation on the ordered punctures and on the bare denominator and numerator coordinates of the equation, separately. The corrections are polynomial. The directions to be corrected are the common kernel of the differentials of the algebraic-coefficient relations on the bare tuple. Neither Hodge flag coordinates nor a Betti comparison matrix occur in this tangent space.

The separated-center criteria leave open the isolated-pole assertion and their respective arithmetic tests. The analytic Zilber–Pink reduction still uses the rational point test.

## Real punctures and finitely many tests across all ranks

In `ZilberPink.ScottMotion.RealSites`, [`integral_iff_finiteLists`](../ZilberPink/SpectrumCoverFinite.lean) tests the open universal conjugate trace assertion using a finite list of systems **across all ranks** for each finite set $P$ of punctures. A nonempty list requires $0,1\in P$ and every other puncture to be a real transcendental number in $(0,1)$. At least two punctures must be algebraically independent. A system of rank $s$ occurs precisely when it belongs to the previously selected moving list at $(P,s)$ and

$$
x<\frac{y}{1+s}\qquad (x,y\in P,\ x<y).
$$

In particular any interior puncture $x$ forces $1+s<1/x$. The test asks for `SeparatedSpectrum.HasRealSamples` at the ordinary default mark of each listed variation. This checks realness of finitely many ordinary loop traces at nearby algebraic specializations of one normalized equation. Both the original equations and their specializations can have complex coefficients. The specializations may also have nonreal punctures. The lists are non-effective, and there remain infinitely many possible configurations and specializations.

The [rank-dependent test](../ZilberPink/SpectrumCoverRank.lean) also allows any fixed lower bound on the transcendence degree of $P$ and thresholds $c(|P|)/(1+s)^d$ for any positive function $c$ and positive integer $d$. More general thresholds satisfy [`Admissible`](../ZilberPink/SpectrumCoverDecay.lean). The finite-list conclusion uses the inverse powers. This separation of real sites concerns their relative positions. It requires no arithmetic lower bound on polynomial values.

For the proof, [any regular finite covering](../ZilberPink/SpectrumCoverTransfer.lean) of punctured lines preserves the universal test in both directions. The representation on the covering line embeds as one sheet in the pullback of its direct image. Thus a positive-degree polynomial carrying the original sites and critical points into a new puncture set [transfers the universal implication](../ZilberPink/SpectrumCoverPolynomial.lean) by deleting the remaining preimages. Repeated application of $(z-\operatorname{Re}a)^2$ for a nonreal site $a$ makes all sites real. A Belyi polynomial compresses the algebraic sites and its own critical values into $\{0,1\}$. Squaring, $t/(1+t)$ and $4t(1-t)$ bring the sites into the closed unit interval with no additional algebraic sites. One can delete arbitrarily many independent interior points. Finally the power map $t\mapsto t^n$ decreases the ratio of each pair of positive sites exponentially. Its [direct image](../ZilberPink/SpectrumCoverDegree.lean) costs at most $nr$ in lattice rank for a system of rank $r$, and the moving adjoint has rank at most $(nr)^2$. This balance proves the rank-dependent criterion. It does not settle the realness assertion.

One finite certificate criterion is [`integral_iff_primitiveCertificates`](../ZilberPink/SpectrumCoverIrreducible.lean). Use the same constraints on the real sites and the rank, but take the [finite representatives](../ZilberPink/PrimitiveMotionList.lean) for **rationally irreducible** moving systems of ranks $3$, $6$ or $s\ge 8$. This gives the [finite list](../ZilberPink/SpectrumCoverPrimitive.lean) `primitiveList P`. The monodromy dimension equals the lattice rank of each item. Rational irreducibility excludes proper nonzero invariant subspaces defined over $\mathbb Q$. Complex irreducibility is unnecessary. The lower ranks considered when decomposing a moving system satisfy the same spacing condition, since it gets weaker at lower rank.

For each item take [one chosen normalized equation](../ZilberPink/SpectrumCoverCertificates.lean). Its splitting indices satisfy $|d_i|\le s(3|P|+2)$. The open assertion `PrimitiveCertificates` asks for a finite [rank certificate](CERTIFICATES.md) for that equation. By `EquationChoice.certificate_iff` any such choice works. Equivalently, `integral_iff_primitiveSamples` uses nearby algebraic specializations of the irreducible representatives. The profile bound imposes no degree or height bound on the polynomial relations in a certificate. `analyticZilberPink_iff_rational_of_primitiveCertificates` reduces the analytic conjecture to `RationalPointTest` under `PrimitiveCertificates`.

## Finitely many realized centers for each arithmetic closure

[`RealSites.PoleData.integral_iff_certificates`](../ZilberPink/PoleSpectrumConclusion.lean) makes the preceding test countable. It uses ordered real sites. A distinguished subset lists the true punctures of the variation. The other sites encode coefficients and are ordinary points of the original equation. In particular this is a test on **augmented** configurations. The number of auxiliary sites can grow with the equation.

Every complex numerator coefficient can be decoded from eight positive sites using the fixed formula

$$
\frac{a}{b^2}-\frac{c}{d^2}
+ i\left(\frac{e}{f^2}-\frac{g}{h^2}\right).
$$

[Each positive ratio](../ZilberPink/PoleSpectrumRatios.lean) can be realized using two new, sufficiently small, real transcendental sites. All sites still satisfy the rank-dependent spacing constraint. The denominator is the product of the linear factors at the distinguished punctures. For a tuple of length $n$ the [construction](../ZilberPink/PoleSpectrumConstruct.lean) ensures that the rank is at most $n$ and each numerator polynomial has degree less than $n$. Only finitely many choices of rank, subset and coordinate indices remain. No comparison frame or Hodge filtration is encoded by the extra sites.

There are countably many affine Zariski closures of tuples over the algebraic numbers. For each closure and each [eligible pattern](../ZilberPink/PoleSpectrumCases.lean), choose one tuple with that exact closure decoding the chosen normalized equation of a member of the irreducible list on its true punctures. Test its finite rank certificate. Thus only finitely many genuinely realized centers are used per closure, even across all ranks. Two tuples with identical closures are simultaneous conjugates over the algebraic numbers. The rational decoder commutes with this action, so [integrality over all conjugates](../ZilberPink/PoleSpectrumEquation.lean) is invariant for each pattern. For a separate specialization theorem on the equation coefficients themselves, including collisions, see [the integer certificate guide](CERTIFICATES.md#specialization-even-at-a-collision).

Alternatively, `integral_iff_oneCenter` tests all eligible patterns at **one** tuple with the exact closure, using ordinary trace integrality for every conjugate of each decoded equation. The common tuple need not realize all the variations. Neither version gives an effective way to recognize eligible patterns, select realized centers, find the certificates or determine the arithmetic closure of the original punctures together with the auxiliary data. The assertion that the certificates exist remains open.

## Arithmetic comparison through rational maps

The [naturality theorem](../ZilberPink/GaloisFunctionAction.lean) compares the arithmetic actions on the profinite fundamental groups of two marked punctured planes. For a rational function regular off the source punctures and avoiding the target punctures, the induced homomorphism commutes with any common field automorphism preserving both pointed planes and the two coefficient polynomials. The proof [pulls back each finite covering](../ZilberPink/GaloisFunctionModel.lean) and multiplies its coordinates by a common power of the denominator to preserve polynomial growth. It does not apply a discontinuous field automorphism to a topological path.

[The character comparison](../ZilberPink/GaloisFunctionDiagram.lean) permits extra algebraic punctures on both planes. Let two rational functions over the algebraic numbers map the smaller planes into a third, taking algebraic marks to the same value. All punctures must be algebraic. Suppose the second map is a finite covering. For some fixed positive integer $k$, the two integral variations must give equal ordinary traces on the $k$-th powers of every pair of loops with the same image in the third fundamental group. Finiteness of the Galois orbit of the second dyadic character then implies finiteness for the first, on the original planes. The ranks may differ.

The [power comparison](../ZilberPink/GaloisFunctionCompare.lean) uses the factorial of the subgroup index to lift a fixed power of every loop. Density and compactness extend the comparison to the completions. Injectivity on the covering side makes those lifts unique. [Finite orbit](../ZilberPink/GaloisFunctionStable.lean) means that an open Galois subgroup fixes the entire character. The [power trace theorem](../ZilberPink/PowerTraceVariation.lean) recovers finiteness for the original character. This is an alternative route to an arithmetic input in [§§2–4](../../main.tex) for systems admitting the indicated ordinary comparison. It supplies no general estimate comparing complex energies with dyadic residues.

## Rank two on any line with algebraic punctures

[Finite dyadic trace orbit](../ZilberPink/EllipticDyadicRank.lean) holds for **every** integral polarized variation of rank at most two on $\mathbb C\setminus P$ with $P$ finite and algebraic, at any algebraic basepoint. The weight, filtration indices and number of punctures are unrestricted. This gives the [Hodge return test](../ZilberPink/WeilResidueArithmetic.lean). [The two arithmetic conclusions](../ZilberPink/EllipticDyadicAdjoint.lean) for each moving adjoint are its dyadic extension at finite index and a filtered differential equation with bracket defined over the algebraic numbers. They apply also in higher rank when, on a finite-index subgroup of ordinary loops, the character belongs to the algebra generated by matrix entries and inverse matrix entries of such rank-at-most-two systems. A virtual tensor subquotient suffices. These statements do not identify complex monodromy with a prescribed Galois translate.

The proof separates two cases. Zero period gives finite monodromy. Otherwise a Tate shift and a lattice change yield an elliptic atlas with the same loop traces. Its [modular function](../ZilberPink/ModularDescentScalar.lean) is rational with algebraic coefficients. After removing critical points and the preimages of the branch values of the Legendre $j$-function, the [Legendre side](../ZilberPink/EllipticDyadicCover.lean) is a finite covering. At an algebraic ordinary center the two equations [realize the same varying projective row](../ZilberPink/EllipticDyadicPaired.lean) over a local inverse branch of $j$. Paired paths have the same projected path, along which analytic continuation is unique. Their return matrices in suitable frames agree up to a scalar. Polarization makes the squares of their determinants one, so [fourth powers have equal traces](../ZilberPink/EllipticDyadicCompare.lean). The [comparison through a covering](../ZilberPink/GaloisFunctionDiagram.lean) now applies to the [thrice punctured sphere](../ZilberPink/FrickeHodge.lean).

The [change of basepoint theorem](../ZilberPink/GaloisMarkAction.lean) applies to arbitrary ranks and complex punctures. If the same field automorphism preserves the punctures and fixes both marks, path transport intertwines its two actions up to a **single inner conjugation** on the profinite fundamental group. For any finite list of conjugated covering pairs, a connected normal covering dominates their marked target sheets. The proof [finds a common path correction](../ZilberPink/GaloisMarkLift.lean) there and uses compactness to obtain one correction for all pairs. As trace is invariant under conjugation, [the finite-orbit conclusion](../ZilberPink/GaloisMarkCharacter.lean) applies also at marks deleted in the comparison.

This gives the arithmetic tests of [§§2–5](../../main.tex) in this range by a modular argument. Neither a rigidity index nor a finite braid orbit is assumed. The argument does not establish the general arithmetic energy comparison.

## Dyadic orbits on a fixed complex line

Let $P$ be any finite subset of $\mathbb C$, and $x\in\mathbb C\setminus P$. Put $K=\mathbb Q(P,x)$. The group $G$ of field automorphisms of $\mathbb C$ preserving $P$ as a set and fixing $x$ [acts on the profinite completion](../ZilberPink/TraceCorrespondence/MarkedAction.lean) of the topological fundamental group of the punctured line at $x$.

For a polarized integral variation $V$ of pure Hodge structure, let $\chi_V$ send a profinite loop to the trace of its $2$-adic monodromy. The orbit of the **whole function** $\chi_V$ under $G$ is finite in each of the following cases.

- [Lattice rank at most three or algebraic monodromy dimension at most five](../ZilberPink/TernaryRigidity/Orbits.lean). The weight, punctures, mark and rational isometry class of the polarization are unrestricted.
- [Simple monodromy Lie ideals](../ZilberPink/TernaryRigidity/Orbits.lean) of dimension three, each defined over $\mathbb Q$. Monodromy may permute these ideals.
- [Rational ideals of filtered rank at most one](../ZilberPink/ModelConjugation/Ideals.lean) spanning the monodromy Lie algebra, with monodromy neat or generated by unipotents.

See the [arithmetic transport theorem](TUBES.md#arithmetic-transport-over-one-number-field) for comparison across different lines and the [two open tests](TUBES.md#what-remains-for-the-full-trace-action) in arbitrary rank.

### One field for all finite orbits of bounded rank

For each rank bound $R$, [`uniform_line_field`](../ZilberPink/TernaryRigidity/Orbits.lean) gives a finite extension $F/\mathbb Q(P)$ inside $\mathbb C$ and an integer $N$. Neither depends on the mark $x$. Write $G_x$ for the group $G$ above and $H_x$ for the pointwise stabilizer of $F$ in $G_x$. For **every** $V$ of rank at most $R$ whose orbit is finite, $H_x$ fixes $\chi_V$ and
$$
\#(G_x\cdot\chi_V)\le [G_x:H_x]\le N .
$$

For $R=3$, `uniform_line_three` removes the orbit hypothesis. The proof uses the [fixed-mark field](../ZilberPink/TraceCorrespondence/Uniform.lean) at a rational mark outside $P$ and [change of mark](../ZilberPink/TraceCorrespondence/Relative.lean). Finiteness transfers between marks. Equality of orbit sizes at different marks is unnecessary. The field controls which automorphisms fix the function. It need not contain its values or define the variation. A finite orbit allows infinitely many distinct trace values.

### Half-turns on the period conic

The [orbit theorem](../ZilberPink/TernaryRigidity/Orbits.lean) allows monodromy to permute the three-dimensional simple ideals of the moving adjoint. Each ideal must still be defined over $\mathbb Q$ in the given marking. The argument uses rational non-null axes and works even when the null conic has no rational point.

1. Let $H$ be the kernel of the moving monodromy modulo four on the completed loop group. [Ordinary returns in $H$](../ZilberPink/TernaryRigidity/Monodromy.lean) belong to the connected generic group, whose Lie algebra acts by inner derivations. They commute with each ideal projection, and density extends these identities to $H$. On one ideal with form $Q$, multiply each return matrix by its determinant to get a continuous representation $\rho$ of $H$ in $\mathrm{SO}(Q,\mathbb Q_2)$. Choose $M>0$ with $g^M\in H$ for every completed loop $g$. The function $u(g)=\rho(g^M)$ need not be a homomorphism. For $h\in H$ it satisfies $u(hgh^{-1})=\rho(h)u(g)\rho(h)^{-1}$. On every subgroup of finite index the values of $u$ have trivial centralizer in this special orthogonal group.
2. [Transport to the mark](../ZilberPink/TernaryRigidity/Window.lean) selects the local summand corresponding to the chosen ideal. Where its highest Hodge line moves with nonzero derivative, it gives a [local inverse to the highest-ray coordinate](../ZilberPink/TernaryRigidity/Disk.lean). Half-turns about rational axes near the real middle Hodge line give analytic correspondences. Matching this summand alone forces a drop in the Mumford–Tate dimension on the square. Otherwise the match would persist with one point fixed, contradicting motion. The graph thus lies in a countable union of proper [algebraic Hodge loci](ALGEBRAICITY.md), yielding a [polynomial equation](../ZilberPink/PermutedSpinGraph.lean) whose derivative in the target coordinate is nonzero off a discrete set on the branch. [Continuation](../ZilberPink/TernaryRigidity/Returns.lean) along paired loops, taken to the power $M$, makes the specified half-turn intertwine the two values of $u$.
3. Fixing finitely many auxiliary parameters allows both changes of path to the mark to be corrected inside $H$. The [twisted intertwiners](../ZilberPink/TernaryRigidity/Intertwining.lean) then lie in a compact set. Triviality of the centralizer forces convergence to the original intertwiners as more parameters are fixed. [Simultaneous lifts](../ZilberPink/TernaryRigidity/Branches.lean) preserve the involution and triple-product identities. For nearby, pairwise nonorthogonal axes, [reversing a triple product](../ZilberPink/TernaryRigidity/HalfTurns.lean) detects collinearity. A projective frame and [finite incidence constructions](../ZilberPink/TernaryRigidity/Triangle.lean) identify the [projectivity on the disk](../ZilberPink/TernaryRigidity/Deformation.lean). [Continuation through overlapping charts](../ZilberPink/TernaryRigidity/Holonomy.lean) around $g^M$ gives projective conjugacy of $u(g)$ and its twist. This works for each ordinary loop $g$ even when the mark is critical.
4. Cubing the normalized trace removes the projective scalar. Squaring removes the determinant sign. Continuity resolves both finite ambiguities. Summing over the ideals gives eventual equality of the moving traces on $M$th powers. The parameters fixed so far can depend on the word. [Finite word tests](../ZilberPink/TernaryRigidity/Words.lean) on the cyclic group of $g$ first give agreement on every power of $g^M$. The eigenvalues at $g$ are among the $M$th roots of those at $g^M$. Thus only finitely many traces are possible at $g$. Continuity gives eventual equality there. A second finite test on the fundamental group and density give equality on the whole completion. [Eliminating auxiliary parameters](../ZilberPink/TraceCorrespondence/Uniform.lean) gives finite orbit. The moving adjoint criterion transfers finiteness to the original variation.

### Proof and prior results

The earlier [Legendre comparison](../ZilberPink/TraceCorrespondence/Isotropic.lean) is a separate proof when the polarization has a nonzero rational isotropic vector. A [nontrivial projective unipotent](../ZilberPink/SpinLiftCriterion.lean) suffices. The argument also gives the rank-two input.

1. Zero period dimension gives finite monodromy. Otherwise the [null conic and Legendre period](../ZilberPink/SpinGraphConstruct.lean) give an equation $q(X,Y)=0$. On the locus $\partial_Y q\ne0$, a fixed positive power of every ordinary source loop has a partner. For **every** pair at the chosen marks, the [return matrices](../ZilberPink/SpinLoopSpectrum.lean) in suitable frames satisfy $U=c\,\operatorname{Sym}^2 T$, $c^6=1$ and $\det(T)^2=1$. Hence $\operatorname{tr}(U^6)=\operatorname{tr}(T^6)^2-1$.
2. An automorphism fixing the equation and preserving both marked lines preserves the [closure of the pairs](../ZilberPink/TraceCorrespondence/PairedLoops.lean) in the **product** of the profinite completions. In a product neighborhood it suffices to match the endpoints on two connected finite covers. [Path connectedness inside a locally closed set](../ZilberPink/TraceCorrespondence/Components.lean) gives new paths through the conjugated endpoints. Field automorphisms need not be continuous for the classical topology.
3. To fix auxiliary complex parameters, use [Hilbert’s Nullstellensatz and basis theorem](../ZilberPink/TraceCorrespondence/Coefficients.lean). The action on loops depends only on the automorphism on the relative algebraic closure of $K$. Fixing finitely many coefficients algebraic over $K$ lets one choose another automorphism agreeing there and fixing the auxiliary parameters. The parameters themselves may be transcendental.
4. The [transfer theorem](../ZilberPink/TraceCorrespondence/Transfer.lean) uses continuity, invariance of trace under inner conjugation when changing marks and [descent from a positive power](../ZilberPink/PowerTraceVariation.lean). The input on the Legendre line comes independently from the [two-generator identity](../ZilberPink/FrickeHodge.lean). Once isotropic rank three is proved, it applies to the moving adjoint of a nonconstant rank-two system. The [substitution kernel modulo four](../ZilberPink/ArithmeticTraceFixed.lean) gives uniformity for all finite orbits up to the rank bound.

For the classical background see the guides to [Hodge locus algebraicity](ALGEBRAICITY.md) (Cattani, Deligne and Kaplan), [Riemann existence and base change](COVERS.md) (SGA 1, XII.5.1 and Landesman, Theorem 1.1), and [two-generator trace identities](TRACE.md) (Vogt and Goldman).

### What this establishes in the manuscript

For a smooth irreducible [arithmetic covering curve](COVERS.md#arithmetic-actions-in-the-original-integral-lattice), `finiteTrace_ternary` and `finiteTrace_small` prove finite orbit at each algebraic mark under either of the first two hypotheses. The number of sheets is unrestricted.

For algebraic punctures and mark on the line this proves the **finite-orbit conclusion** of [§2](../../main.tex) in the stated cases, independently of Lemma 2.2. Together with the ordinary trace theorem it gives a [dyadic adjoint extension](../ZilberPink/ScottLine.lean) on an open subgroup of finite index and a presentation of the **moving Lie system** with connection, filtration and bracket over the algebraic numbers. See [the adjoint criterion and its relation to Litt’s work](REALIZATION.md).

For arbitrary complex punctures, [geometric transport in a pointed family](TUBES.md#geometric-transport-at-a-generic-parameter) is controlled by a subgroup of $G$ fixing every algebraic number. The full marked orbit theorem therefore gives [integral Betti inclusion](../ZilberPink/FamilyComparison/Betti.lean) in the cases above. The quantitative trace comparison in Lemma 2.2, general filtered descent in §5 and comparison with the arithmetic fundamental group over a number field in §6 remain open.

## The same three-point tests for two arithmetic questions

Fix **one** algebraic mark on $\mathbb C\setminus\{0,1\}$. [One finite list per rank](../ZilberPink/DyadicPullCriterion.lean) suffices separately for the two questions on [arithmetic lines in §§2–5](../../main.tex). Passing the ordinary tests on the lists is equivalent to existence of a filtered moving connection with bracket over the algebraic numbers for every integral variation on every line with algebraic punctures. Passing the [Hodge return tests](../ZilberPink/WeilResidueArithmetic.lean) is equivalent to finiteness of every such dyadic character orbit at every algebraic mark. The latter supplies the dyadic adjoint extension at finite index also on a smooth arithmetic covering curve with its specified projection. The two tests use the same representatives. There is no implication here that passing one test gives the other.

[The bounded statement](../ZilberPink/DyadicPullPrimitive.lean) uses lists up to $N$ for systems on the three-point line of monodromy Lie dimension at most $N$, with no bound on their original ranks. Every list entry is an actual moving adjoint of weight zero with rationally irreducible monodromy, full monodromy Lie algebra and period rank one. Its rank equals its monodromy Lie dimension. The [remaining ranks and conditions](../ZilberPink/FrickeIdealResidual.lean) are rank $6$ or at least $8$, failure of the invariant small-ideal criterion for a presenting system, and $\sum_i\operatorname{rank}(M_i-1)>2r$ for every meridian circuit of the tested system of rank $r$. [Induction](../ZilberPink/DyadicPullPartition.lean) uses complementary invariant rational subspaces, additivity of characters and the original-to-moving trace equivalence. Finite character representatives exist at each rank. No effective enumeration or uniform cap on the ranks is asserted.

On a line with different algebraic punctures, enlarge the puncture set to obtain a polynomial [Belyi covering](../ZilberPink/DyadicPullBelyi.lean) of the three-point line. For a given covering of degree $d$ and original rank $r$, [lists through rank $(dr)^2$](../ZilberPink/DyadicPullDegree.lean) suffice. The direct image has rank at most $dr$, and the pullback of that image contains the restricted original representation.

The [pullback theorem](../ZilberPink/DyadicPullRegular.lean) preserves and reflects finite dyadic trace orbit for **every nonconstant regular map** between two lines with algebraic punctures. The algebraic marks may be chosen independently. When the target omits at least two finite points, the [map automatically admits algebraic coefficients](../ZilberPink/DyadicPullOmitted.lean). For each omitted value the numerator of the corresponding difference has roots only among the source punctures. Comparing the two differences under automorphisms fixing all algebraic numbers removes the scalar ambiguity. With fewer punctures the target has constant periods. In the nonconstant case [finite index](../ZilberPink/DyadicPullLoop.lean) supplies lifts of one fixed power of every completed loop. Galois equivariance and change of mark then give the result by [power traces](../ZilberPink/DyadicPullCharacter.lean). The [joint pullback statement](../ZilberPink/DyadicPullInduced.lean) also uses the ordinary conjugate-spectrum theorem.

These reductions do not prove that the remaining representatives pass either test or that an arithmetic transport has the comparison with ordinary energy required in the manuscript.

## Rank three in a split integral marking

[SpinSquareSpectrum.lean](../ZilberPink/SpinSquareSpectrum.lean) proves integral traces of all ordinary conjugate returns, as well as existence of a moving loop realization, for a class of rank-three variations on **arbitrary complex punctured lines**. It suffices for the polarization at one point to have

$$
 Q(v,v) = c (v_0v_2-v_1^2),\qquad c\ne 0 .
$$

One can also use a different polarization and lattice, provided they satisfy [ReferenceLattice](../ZilberPink/ReferenceLattice.lean) and give this formula in the new integral basis. The input is a condition on a ternary quadratic form. There is no rank-two system or character identity to supply.

[Integral isometries](../ZilberPink/SpinSquareIsometry.lean) in this marking are symmetric squares of unimodular matrices up to sign. The proof uses the primitive rays of the conic. An [adapted holomorphic frame](../ZilberPink/SpinSquareLocal.lean) gives a nowhere vanishing top column, multiplied by the determinant of the frame to account for the determinant twist. Its line lies on the conic and is nonreal by polarization. After orienting each patch, holomorphic square roots give vectors with slopes in the upper half-plane. These vectors select unique integral transitions of determinant one, with the cocycle identity on triple overlaps. This constructs an [actual rank-two integral variation](../ZilberPink/SpinSquareAtlas.lean). On every path its symmetric-square transport agrees with the original transport twisted by the determinant, in the corresponding oriented markings. Squaring a loop removes the twist. The result follows from the [rank-two theorem](../ZilberPink/EllipticMotionConclusion.lean) and the [power trace criterion](../ZilberPink/TensorMotionConclusion.lean).

The split integral marking is a restriction. An arbitrary indefinite rational ternary form may have no rational null ray. Even with null rays, a rational basis putting the form in these coordinates need not preserve an integral monodromy lattice. The [proof using the null conic](#ordinary-conjugate-traces-in-rank-three) treats the ordinary trace question without this restriction.

Audit names under `ZilberPink.Fuchsian.SpinSquare` include `Isometry.decompose`, `SplitForm.top`, `exists_roots`, `Roots.atlas`, `Roots.transport`, `Roots.trace_square`, `Roots.character`, `omits_of_lattice`, `omits_of_splitForm`, `integral_spectra`, and `realization`.

## An unconditional case with unipotent meridians

Given a rank-three integral variation on $\mathbb C \setminus P$, fix a [generating circuit](../ZilberPink/ScottGenerators.lean) of meridians for $P$ and infinity. Omit any one place. If the return matrices at the remaining places are unipotent, [ordinary conjugate traces are integral](../ZilberPink/SpinLiftMeridians.lean), and a moving loop realization exists. There is no restriction on the number or arithmetic nature of the punctures. In fact one may test unipotence of $T(A)=\det(A)A$, allowing a sign. The circuit can omit one place because the partial products start and finish at the identity and generate the fundamental group.

Another sufficient test is that the polarization has a nonzero rational null vector and $1+\operatorname{tr}(T(A))$ is a **nonzero** rational square on a generating set. This also allows some matrices that are not unipotent up to sign. In the unipotent test the null vector is automatic whenever some $T(A)$ is nonidentity. Indeed $T(A)-1$ then has a nonzero rational vector in both its kernel and its image. Isometry forces this vector to be null. If every tested $T(A)$ is the identity the monodromy group is finite.

The null vector yields [rational split coordinates](../ZilberPink/SpinLiftForm.lean). A special orthogonal matrix in these coordinates is the symmetric square of a complex matrix $B$ of determinant one. The trace test ensures $\operatorname{tr}(B)$ is rational and nonzero. A [matrix identity](../ZilberPink/SpinLiftTrace.lean) expresses $2\operatorname{tr}(B)B$ in the entries of the symmetric square. This gives rational lifts for the generators. By [commensurability](../ZilberPink/SpinLiftLattice.lean), the lifts preserve a common lattice. Its symmetric square gives a new integral marking of the entire original system in which the polarization has the required split form. No choice of lifts compatible with group relations is needed at this step. The [root charts](../ZilberPink/SpinSquareAtlas.lean) supply compatible integral transitions.

The square test need only hold for generators. It is not asserted for all quasi-unipotent matrices. The [proof using the null conic](#ordinary-conjugate-traces-in-rank-three) treats the ordinary trace question without this restriction.

Audit names under `ZilberPink.Fuchsian.SpinSquare` include `Standard.rational_lift`, `exists_integral_basis`, `Isotropic.coordinates`, `exists_split_lattice`, `isotropic_of_unipotent`, `omits_of_generators`, `omits_of_projective_unipotents`, `omits_of_square_meridians`, `omits_of_unipotent_meridians`, `integral_spectra_of_meridians`, and `realization_of_meridians`. Also see `ZilberPink.Coordinates.Variation.closure_meridians_except`.

## Permuted ternary factors

For a smooth model and a monodromy splitting `D`, [`Dimension.TernaryIdeals`](../ZilberPink/SpinDimensionIdeals.lean) requires **every** minimal nonzero complex Lie ideal of the moving monodromy algebra to have dimension three and to be rational in its lattice coordinates. Rationality here means stability under every field automorphism of ℂ acting on the coordinates. Monodromy may permute the ideals. This condition can fail if arithmetic conjugation exchanges two distinct complex ideals.

[`TernaryIdeals.local_splittings`](../ZilberPink/SpinDimensionSplitting.lean) constructs fixed rational projections and sections for all the blocks. In the marking centered at any point, they intertwine the nearby Hodge tori, and the polarization of each block is fixed. The block indices are −1, 0, 1. Indeed, [without adjacent indices](../ZilberPink/SpinDimensionFlat.lean) horizontality would make the local filtration constant. A nonzero vector of a nonnegative step would then [stay in the middle step](../ZilberPink/SpinDimensionVisible.lean) of the moving adjoint, contradicting rationality of the simple ideals and the fixed-part theorem. This construction gives local flags and does not require globally labeled summand variations.

The pointwise [`Splits` presentation](../ZilberPink/SpinDimensionDefs.lean) needs only polarized ternary blocks of these indices, rational quotient matrices and sections that intertwine the two tori, and the identity as the sum of the section–projection products. [The rank equals the rank of the ordered sum](../ZilberPink/SpinDimensionBlocks.lean). [Each block adds one](../ZilberPink/SpinDimensionList.lean) exactly when its orbit rank is one and its highest line matches no later block. A [match](../ZilberPink/SpinJointRank.lean) is an invertible rational change taking one highest line to the other and multiplying the pairing by a nonzero scalar. The proof uses the [rank identity for three systems](../ZilberPink/PairLossRank.lean). [`Splits.compare`](../ZilberPink/SpinDimensionCriterion.lean) shows that retaining all zero ranks and matches between distinct positive-rank blocks prevents the rank from increasing.

For the moving adjoint the generic orbit dimension is exactly one third of the lattice rank. [The Lie centralizer of the grading](../ZilberPink/SpinDimensionGeneric.lean) has dimension at most the number of blocks, since on each block its skew endomorphisms are multiples of the grading. At a maximal point the dimension of the point Lie algebra equals the moving lattice rank. The commutator rank identity gives [the exact generic orbit dimension and the drop criterion](../ZilberPink/SpinDimensionModel.lean). A point has smaller orbit dimension precisely when some block has rank zero or two distinct rank-one blocks match. [The punctured-line version](../ZilberPink/SpinDimensionLine.lean) also applies at ramification points and allows arbitrary complex punctures.

[`TernaryIdeals.iff_of_finite_index`](../ZilberPink/SpinDimensionPullback.lean) compares any two splittings before and after a regular pullback if the pulled-back monodromy has finite relative index at one mark. [Rational Lie conjugacy](../ZilberPink/SpinDimensionConjugate.lean) transports both ideal dimensions and rationality between markings. [Full monodromy Lie algebra and generic orbit dimension](../ZilberPink/SpinDimensionIndex.lean) persist under the same condition if the original variation has full monodromy Lie algebra. The condition follows in particular from [surjectivity on loops](../ZilberPink/AAGCurveBasepoint.lean). These are geometric rank and transport results. Arithmeticity of the drop sites and finiteness of optima require separate arguments.

## From special divisors to all codimensions

On a principal open of complex affine space given by a nonzero polynomial over the algebraic numbers, `ScalarIncidence.arithmetic_specials` proves that all special subvarieties of a variation are defined over the algebraic numbers under two hypotheses. The special divisors must be defined over that field. Also, at each point finitely many local holomorphic scalar equations vanishing there must detect its orbit rank. In `DetectsAt`, each equation either vanishes throughout the germ or forces a drop in the dimension of the point group. Their simultaneous zeros must have orbit rank at most that of the center.

To see why a divisor test works, consider the zero germ of one equation. The drop locus is covered by countably many proper special subvarieties. If no finite subfamily covers the germ, an ultrafilter avoiding every member lifts to a holomorphic parametrization on which the equation vanishes. Baire category and analytic continuation on a ball force one member to cover that parametrization. This contradiction gives a finite subcover. Projection of a scalar zero germ onto one fewer coordinate dimension has image with interior in suitable linear coordinates. The dimension bound then gives a finite cover by divisors alone.

A nonzero polynomial over the algebraic numbers vanishes on this finite union. Choose an algebraic direction in which the polynomial restricted to the line through the center is nonzero. Its initial vanishing coefficients stay zero along the arithmetic closure of the center. Thus on nearby parallel lines based at points of that closure, a sufficiently small root must be zero. The holomorphic equation has a small root by Weierstrass preparation and root continuity. It therefore vanishes locally on the arithmetic closure. This argument tolerates multiple roots. Applying it to the finitely many equations at a generic point of a subvariety shows that passing to its arithmetic envelope leaves the generic orbit rank unchanged.

### Ternary ideals and lines

`AffinePrincipal.exists_surjective_special_line` meets a prescribed nonempty Zariski open of a special divisor by a special point on an arithmetic punctured line. The map takes algebraic parameters to algebraic points and is surjective on fundamental groups at every basepoint. The direction is transverse at an immersed point of the divisor and keeps the top degree of the boundary polynomial. The arithmetic intercept is chosen to meet the divisor, avoid containment in a specified proper closed set, and carry the ambient fundamental group by the monic projection argument.

`Dimension.TernaryIdeals.detects` verifies scalar detection on the moving adjoint when every simple monodromy Lie ideal is three-dimensional and rational in the given marking. Local splittings give holomorphic sections of the highest lines. In a chart of the isotropic conic, one scalar determinant suffices to preserve a given rational similarity between two such lines. Comparing a rank-zero factor with its fixed central flag keeps its rank zero. For each matched pair the comparison preserves the matching. The joint rank test proves the required bound without global ordering of the factors.

`Dimension.TernaryIdeals.moving_of_loops` and `moving_of_source_loops` accept the arithmetic special-point test on lines for the moving or original system, respectively. `arithmetic_of_loops` gives arithmeticity for the original weight-zero system with full monodromy Lie algebra. These slicing lemmas separate the punctured-line input from the higher-dimensional argument. They give a field of definition, without a bound on the number or degree of special subvarieties.

## Arithmetic special subvarieties for permuted factors

For the moving adjoint under the rational ternary ideal hypothesis [the line test is proved](../ZilberPink/SpinArithSpecial.lean). As a consequence, [all its special subvarieties on any arithmetic principal open](../ZilberPink/SpinArithPrincipal.lean) are defined over the algebraic numbers. This also holds for the original system under full Lie monodromy or equality of its period and generic orbit dimensions. The assertion includes period dimension zero and every codimension. There is no isotropy assumption over $\mathbb Q$ in this result. It gives no degree bound or finiteness of optima by itself.

On the punctured line, [ordinary conjugate traces](../ZilberPink/SpinArithFrame.lean) give an arithmetic equation and bracket in coordinates adapted to the filtration. The discrepancy of a field derivation in these coordinates is [inner](../ZilberPink/SpinArithInner.lean) and traceless on each ideal. Two arguments are needed to rule out rank drops.

1. Suppose a field derivation moves the parameter. If an analytic scalar $f$ vanishes there and at that same point
   $$
   \delta(f^{(m)})=c f^{(m)}+\delta(x) f^{(m+1)}\qquad(m\ge0),
   $$
   [all its Taylor coefficients vanish](../ZilberPink/SpinDriftZero.lean). This proves [persistence of filtration membership](../ZilberPink/SpinDriftStep.lean) for suitable eigenvectors. At a transcendental site a stationary highest line would give a vector persisting in the middle step on a moving ideal, which is [impossible](../ZilberPink/SpinArithLive.lean).
2. The local correction enforcing [compatibility up to scalars](../ZilberPink/SpinJetNeutral.lean) with nearby rational matches of each moving line [extends horizontally](../ZilberPink/SpinArithGlobal.lean). It acts by a scalar on each ideal. Tracelessness therefore [makes the correction zero](../ZilberPink/SpinArithPin.lean). Rank zero on one ideal is then excluded by [persistence for a rational rotation](../ZilberPink/SpinArithOne.lean). A match between two ideals gives an analytic comparison on a germ in the external square. [Comparing its jets](../ZilberPink/SpinBiCompare.lean) shows that the two discrepancies intertwine up to a scalar, which vanishes by tracelessness. [The match persists](../ZilberPink/SpinBiPersist.lean) on the original line. This contradicts [maximal rank arbitrarily nearby](../ZilberPink/SpinArithDrop.lean).

### Finite lists with rational three-dimensional monodromy factors

Let *p* be a nonzero polynomial with algebraic coefficients and let *B* be the complement of its zero set in complex affine space. [`SpinProduct.principal_list`](../ZilberPink/SpinProductList.lean) proves that every special subvariety for a finite sum of weight-zero variations on *B* is defined over the algebraic numbers, provided each summand satisfies [`FullTernary`](../ZilberPink/SpinProductFull.lean). This requires equality of the Lie algebras of algebraic monodromy and the generic Mumford–Tate group. Every minimal nonzero complex Lie ideal of the monodromy algebra must have dimension three and be individually invariant in rational coordinates under all field automorphisms of ℂ. Monodromy may permute these ideals. There is no bound on the lattice rank or the number of factors.

On a product of bases, loops in the two coordinates give [independent block actions](../ZilberPink/SpinProductAxes.lean). Every minimal nonzero ideal in the resulting semisimple Lie algebra [comes from one summand](../ZilberPink/SpinProductIdeal.lean), and the inclusion [preserves rationality and dimension](../ZilberPink/SpinProductRational.lean). The product of principal opens is regularly isomorphic to another principal open over the algebraic numbers. [`arithmetic_external`](../ZilberPink/SpinProductPrincipal.lean) applies the [single-system theorem](../ZilberPink/SpinArithPrincipal.lean) there. Pullback along the diagonal gives the result for a pair on the same base, even when its monodromy has dependent factors. [`PairDrop.arithmetic_iff`](../ZilberPink/PairDropField.lean) then gives the list result.

The same argument applies to lists pulled back to a stable model by regular maps equivariant under automorphisms fixing the algebraic numbers. [`principal_square` and `principal_powers`](../ZilberPink/SpinProductList.lean) give fields of definition on the external square and every power with a stable auxiliary base. By [`PairDrop.powers_iff`](../ZilberPink/PairDropFiniteness.lean), joint finiteness for the list still requires control of arithmetic competitors on the ordinary powers.

[Moving adjoints preserve the ideal condition](../ZilberPink/SpinProductMoving.lean). If only the ideal condition holds on the original summands, [`principal_moving`](../ZilberPink/SpinProductRepresented.lean) gives fields of definition for the moving adjoint of any variation locally represented by the sum. The represented variation itself has arithmetic special subvarieties if its monodromy Lie algebra is full or its period dimension equals its generic orbit dimension. Summands of period dimension zero automatically satisfy the ideal condition.

## A field-derivation test at a point of a punctured line

Fix a polarized integral variation on a line with algebraic punctures. Suppose the connection is regular on the line in an arithmetic frame adapted to the filtration. Write $F$ for the local fundamental matrix from flat to adapted coordinates, $x$ for the marked parameter and $L_x$ for the point Lie algebra in the flat marking. For a field derivation $\delta$ of the complex numbers put

$$
 Z_\delta = F(x)^{-1}\big(\delta(F(x))-\delta(x) F'(x)\big).
$$

Here $\delta(F(x))$ acts entrywise on the values. No continuity of $\delta$ is required.

If **one** derivation satisfies $\delta(x)\ne0$ and $[Z_\delta,L_x]\subseteq L_x$, then the point has maximal orbit dimension. It cannot be special. In every tensor format each integral Hodge vector there belongs to the transported Hodge set along every path ending there. The local version of the result takes the arithmetic jet identities and an adapted filtration germ directly. Neither version needs a restriction on weight or rank, full monodromy, or preservation of the polarization by $Z_\delta$.

The polarization projector onto $L_x$ is self-adjoint for the trace pairing. Indeed $L_x$ is stable under polarization adjoint by the infinitesimal similitude identity. Cyclic invariance of trace then makes the projector commute with $\operatorname{ad} Z_\delta$. On the twice-iterated endomorphism system the field discrepancy acts by the iterated commutator and kills this projector. Its entries are rational. The arithmetic jet identities and $\delta(x)\ne0$ force all forbidden filtration coordinates to vanish as germs. Reality gives the weight-zero Hodge condition. Persistence of the projector rules out a strict drop in orbit dimension.

### Scope of the converse

For a moving adjoint with an arithmetic adapted connection **and bracket** (`Permuted.ArithFrame`), maximal orbit dimension implies $Z_\delta\in L_x$ for every derivation. This uses innerness on the moving Lie algebra and transport of its bracket. For any derivation moving $x$, maximality, membership in $L_x$, and normalization of $L_x$ are equivalent. Thus arithmeticity of all special subvarieties of this moving adjoint is equivalent to normalization for every parameter and every field derivation moving it. Normalization at transcendental parameters remains to be established in general. An arithmetic equation and innerness place the discrepancy in the **generic** moving Lie algebra, which can be larger than $L_x$.

There is also a finite obstruction. For a special point, at most $1+r^2$ integer polynomial relations on $(x,F(x))$ suffice so that their common differential kernel contains no tuple

$$
 (b,\ bF'(x)+F(x)Z),\qquad b\ne0,\quad [Z,L_x]\subseteq L_x.
$$

Here $r$ is the rank of the equation. The proof identifies the arithmetic tangent space with evaluations of field derivations. On the arithmetic moving adjoint at a **transcendental** parameter this obstruction characterizes specialness. No bounds on the coefficients or degrees of the relations are supplied. At an algebraic parameter a relation on the parameter alone already excludes every nonzero speed.
