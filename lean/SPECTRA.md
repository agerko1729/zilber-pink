# Conjugate traces on a complex punctured line

The traces here come from ordinary analytic continuation **after** conjugating the coefficients of the differential equation. One automorphism of $\mathbb C$ fixing $\overline{\mathbb Q}$ pointwise acts simultaneously on the coefficients and the punctures. Integrality means that all return **traces** lie in $\mathbb Z$. The return matrices in the identity frame are not asserted to have integer entries. The universal integrality assertion is open. This page gives the proved cases and sharper tests for the [conditional Zilber–Pink deduction](CERTIFICATES.md).

## Ordinary conjugate traces in rank three

For an integral polarized variation of any weight on a complex affine line minus finitely many points, [SpinJetThree](ZilberPink/SpinJetThree.lean) proves integrality of all ordinary conjugate return traces if the lattice rank is at most three. The theorem applies to any logarithmic realization. The automorphism fixes the algebraic numbers, the punctures move with it, and the loops range over all ordinary loops at every mark on the conjugate line. There are no conditions on square classes, rational isotropy of the polarization, irreducibility or the location of the punctures. A moving loop realization exists in these ranks. [SpinJetReduction](ZilberPink/SpinJetReduction.lean) gives the trace result for **any lattice rank** when the dimension of algebraic monodromy is at most five.

The proof uses the algebraicity of special subvarieties on smooth bases and does not need a comparison with the Legendre family. For positive period dimension in rank three, a Tate shift gives three lines with indices $-1,0,1$. In a local flat basis, the highest line traces the null conic of the polarization. Outside isolated critical points it has an analytic local inverse. For any rational isometry $R$ sufficiently near the identity, composition with the projective action of $R$ gives a holomorphic map $f$ between small disks. The highest line determines the splitting, so each pair $(t,f(t))$ has matching Hodge tori. A [countable cover by proper algebraic subsets](ZilberPink/GradingMatchCover.lean) of the self-matches gives a [polynomial relation](ZilberPink/SpinInnerGraph.lean) $p(t,f(t))=0$ whose derivative in the second variable is generically nonzero. The coefficients of $p$ may be complex.

For a field derivation $\delta$ over the algebraic numbers, put $\dot A(t)=\delta(A(t))-(\delta t)A'(t)$. Take a local solution $B$ of $B'=AB-BA+\dot A$ and a fundamental matrix $F$ for the adapted equation. The discrepancy $D(t)=F(t)^{-1}(\dot F(t)-B(t)F(t))$ may be discontinuous. At each center $x$, [the differentiated jets](ZilberPink/SpinJetSolution.lean) of $F$ are represented by the analytic function $BF+FD(x)$. The [implicit jet calculation](ZilberPink/SpinJetImplicit.lean) uses arbitrary finite orders, eliminating the variation of $f$ between the polynomial relation and the vanishing entries outside the highest line in one column of $F(f(t)) R F(t)^{-1}$. It allows zeros of the partial derivative at individual centers. Analytic continuation and the scalar stabilizer of a moving family of conic lines show that [$D(f(t))R-RD(t)$ is constant modulo scalar multiples of $R$](ZilberPink/SpinJetCoherent.lean). The proof never exchanges a field derivation with an analytic limit.

[Nine rational isometries](ZilberPink/SpinRotateBasis.lean) spanning the matrix algebra have nearby fixed lines for the short products used in the proof. The fixed points can differ for every product. After trace normalization, the variations of pair and triple traces vanish. They give an [inner derivation](ZilberPink/SpinInner.lean), hence a [common correction](ZilberPink/SpinPinNeutral.lean) for the nearby rational isometries. The [corrected local solutions](ZilberPink/SpinJetCanonical.lean) agree modulo scalars under a change of marking. The [flat form](ZilberPink/SpinGlobalForm.lean) gives a global trace primitive, and [analytic continuation at ordinary critical points](ZilberPink/SpinGlobalRemoval.lean) finishes the gluing. The [local correction criterion](ZilberPink/SpinGlobalCriterion.lean) works in every rank.

[SpinJetResidual](ZilberPink/SpinJetResidual.lean) restricts the finite lists of rationally irreducible moving systems to **rank six or at least eight**. The normalized equation certificates on these lists are equivalent to the universal ordinary trace condition. The corresponding restrictions on the countable collections of integer relation ideals and of patterns over arithmetic closures give equivalent tests. Under any of these hypotheses the analytic conjecture is equivalent to the rational point test. Passing all remaining tests and establishing the rational point test are still required for that approach. The rank-three result does not identify ordinary return loops with Galois substitutions on étale loops or prove dyadic orbit finiteness. The use of a one-dimensional conic on which the period germ is locally open is important. In particular a general curve in a product of two conics need not have this property for rational actions on the product.

## Rank at most two

[EllipticMotionConclusion](ZilberPink/EllipticMotionConclusion.lean) proves the trace assertion for every integral variation of rank at most two on the complement of any finite set in the complex affine line. The equation may be any logarithmic realization. The weight and Hodge indices are unrestricted. The result gives a [moving loop realization](ZilberPink/MRCover.lean) over a model stable under automorphisms fixing the algebraic numbers. It makes no claim of descent of the whole filtered integral system to that model.

Here are the main steps.

1. A [constant period](ZilberPink/EllipticMotionZero.lean) gives a zero-dimensional monodromy Lie algebra, which settles this case in every rank. Positive period dimension in rank at most two forces rank two and adjacent Hodge indices. [Change the weight and the lattice](ZilberPink/EllipticMotionPositive.lean) to obtain upper half-plane coordinates.
2. Use the nonconstant rational modular function $j(z)$ as a local coordinate. Choose a regular point $x$ with $j(x)$ algebraic and $j'(x)\ne 0$. The mark $x$ need not be algebraic. The [local Legendre frame](ZilberPink/EllipticMotionLegendre.lean) centered at $j(x)$ has Taylor coefficients fixed by arithmetic automorphisms.
3. The [Taylor comparison](ZilberPink/EllipticMotionPartner.lean) produces an invertible local solution for every conjugate equation at the conjugate mark. Its second row agrees projectively with the same nonconstant row germ in the conjugated modular coordinate. This uses the differential equation to compare Taylor coefficients. It requires no continuity of the field automorphism.
4. Delete the poles and critical points of the new coordinate. This [preserves the return spectrum](ZilberPink/MotionRestrictionLoops.lean). Countable continuation of the row germ gives [countably many projective actions](ZilberPink/EllipticMotionBranches.lean) for the return matrices over **all** conjugates. Two matrices with the same action differ by a scalar. Preservation of the conjugated flat form gives determinant squared one. In rank two the [scalar is a fourth root of unity](ZilberPink/EllipticMotionFiber.lean).
5. [Countability of all ordinary traces](ZilberPink/EllipticMotionCountable.lean) implies disk omission, hence integrality by [propagation on the arithmetic closure](MOTION.md#why-the-equivalences-hold).

## Higher ranks from matrix coefficients

[TensorMotionConclusion](ZilberPink/TensorMotionConclusion.lean) applies to families of source systems of different weights, each passing the trace test. Suppose the target character on a subgroup of finite index belongs to the algebra generated over $\mathbb C$ by the source matrix entries and the entries of the inverses. The target then passes the test. This includes **virtual tensor subquotients** of rank-two systems, meaning tensor subquotients after restriction to a subgroup of finite index. Another sufficient condition uses the character evaluated on a fixed positive power of each group element.

An identity of this kind involves only finitely many sources. After a marked transport each source is conjugate to an integral representation. Finite generation of the fundamental group makes the set of such representations countable. [Partition the transports](ZilberPink/TensorMotionPieces.lean) by the integral representations. On each piece the moved coefficients span a finite-dimensional space of functions on the group. [Joint algebraic monodromy](ZilberPink/TensorMotionSystem.lean) transfers the power identity to the transported representations even when different slides would be needed to align the individual sources. A [common annihilating polynomial](ZilberPink/PowerTraceTest.lean) then gives finitely many traces at each word on each piece. The resulting countability suffices.

## Countability of projective branches

Fix an analytic row of length two with nonzero value at an ordinary point.
Two rows [agree projectively](ZilberPink/ProjectiveBranchesAgreement.lean)
when their cross product vanishes on a neighborhood. In a
[countable basis of open convex sets](ZilberPink/ProjectiveBranchesPatches.lean)
the identity theorem forces agreement throughout each overlap and then
throughout the next set. Finite lists of basis elements therefore suffice
to name [all possible return germs](ZilberPink/ProjectiveBranchesCountable.lean).
The proof uses local constancy of reachability along the path.

The same countable set works for [arbitrary analytic coordinate changes](ZilberPink/ProjectiveBranchesCoordinate.lean)
with nonvanishing derivative. [Local fundamental matrices](ZilberPink/ProjectiveBranchesFundamental.lean)
give the required continuation along any based loop of a rank-two equation.
If the initial second row agrees with the fixed germ in the chosen
coordinate, `ProjectiveBranches.countable_returns` in
[ProjectiveBranchesReturn](ZilberPink/ProjectiveBranchesReturn.lean) gives
agreement between the fixed row multiplied on the right by the return
matrix and one of the countably many representatives. This controls
projective row germs. It places no bound on scalar multiples of the matrices.

## An arithmetic system with infinitely many characters under pure slides

The [Legendre pullback](ZilberPink/BraidTwistPlane.lean) uses the polynomial
$t(5/2-t)$ on the plane minus $0,1/2,2,5/2$, marked at $1$.
[Polynomial pullback](ZilberPink/BraidTwistArithmetic.lean) gives its
rank-two integral variation a logarithmic connection over the algebraic
numbers.

The [unit circle and a smaller circle](ZilberPink/BraidTwistCircles.lean)
give loops $C,D$ around the left pair and around $1/2$, respectively.
[Reflection and a real path](ZilberPink/BraidTwistMirror.lean) give a third
loop $E$ around $2$. [Chart transitions](ZilberPink/BraidTwistCrossings.lean)
compute their ordinary return matrices. The [annular twist](ZilberPink/BraidTwistMotion.lean)
fixes every puncture and the mark. Its [action](ZilberPink/BraidTwistAction.lean)
fixes $C,E$ and takes $D$ to $CDC^{-1}$. After $2k$ iterations
the [trace](ZilberPink/BraidTwistTrace.lean) on $DE$ is $2-64k^2$.

In [BraidTwistExample](ZilberPink/BraidTwistExample.lean), every arithmetic
conjugate admits an ordinary comparison along a suitable slide, and the set
of characters over all conjugates and slides is countably infinite. This
disproves the implication from arithmeticity to finiteness under **all** pure
slides on the full ordered configuration space. It imposes no obstruction on
slides restricted to a smaller parameter space and makes no claim about the
profinite Galois orbit. Every ordering of these four punctures belongs to
the exceptional set in the four-dimensional configuration space. This is
distinct from exceptionality on every arithmetic envelope of the tuple.

## Pullbacks of ordinary conjugate trace tests

For a variation on a punctured affine line and a regular map from another such line, [`ScottMotion.omitsDisks_pullback`](ZilberPink/SpectrumPullDescent.lean) passes the ordinary conjugate trace criterion to the pulled-back variation. For a nonconstant map, `omitsDisks_pullback_iff` gives the converse. Any ordinary marks may be used on the two lines. The map need not be surjective, unramified or defined over the algebraic numbers.

The normalized systems presenting the two variations can be chosen independently. In `Fuchsian.Infinitesimal.Equations.Filtered`, [`solvableTangents_pullback_iff`](ZilberPink/SpectrumPullTangents.lean) asserts equivalence of the universal polynomial correction problem for these two presentations. Each bare denominator must be the product of the linear factors at the distinct finite punctures. This compares **solvability** for all arithmetic tangent directions. It gives no identification of the tangent spaces and does not assert either system is solvable.

Every regular map has a scalar representation as a ratio of polynomials, with the denominator nonzero off the deleted sites. The derivative of this rational expression commutes with coefficient conjugation at ordinary points. For each conjugate substitution, path continuation of the pulled-back equation agrees with continuation on the image path. Logarithmic frames persist at each end, including over poles of the substitution, by using the frame at infinity. Gauge comparison then applies even if the pulled-back equation in this frame is not normalized.

For the converse, each conjugate substitution is again dominant. Its image on fundamental groups has finite index. The trace moments of a positive power of a target loop therefore come from source loops. Algebraicity of these moments implies algebraicity of the trace of the loop itself. The resulting countability forces the ordinary integral-spectrum criterion by the established local-to-global trace argument. No claim about the dyadic trace orbit follows here.

For the tests ranging over **all** variations, `ScottMotion.OmissionTest.of_nonconstant` proves that the source test implies the target test.

## Trace integrality at separated parameters

In `ZilberPink.ScottMotion.SeparatedSpectrum`, [`integral_iff_separated`](ZilberPink/SeparatedSpectrumTest.lean) splits the universal integral trace assertion into two open tests. One is `AlgebraicIsolatedPoles`. The second concerns normalized equations at quantitatively separated coefficient tuples. The systems in `Eligible` have weight zero, full monodromy Lie algebra, and lattice rank equal to monodromy dimension. Their finite punctures include 0, 1, and two algebraically independent numbers. The ordinary point is algebraic. Each normalized system has a genuine variation, distinct ordered poles and exactly the indicated polynomial denominator.

The tuple contains all entries of the unmarked universal data with no extra auxiliary coordinates. For some exponent depending on the tuple, each eventually large scale $k$ gives an absolute lower bound $\exp(-k^c)$ on every nontrivial arithmetic polynomial test. The degree, coefficient-field degree and normalized joint logarithmic height are at most $k$. A test is nontrivial when it does not vanish identically on the tuple’s algebraic closure over the algebraic numbers. The initial Betti comparison matrix need not satisfy any quantitative bound. `Eligible.ordered` transfers separation to the ordered punctures. `integral_iff_punctures` gives a variant testing all systems over such separated configurations.

In `exists_separated` a single automorphism fixing the algebraic numbers carries both the poles and all coefficients of one realized system to the new tuple. A common Betti level supplies the new polarized variation, preserves the algebraic monodromy and keeps the same ordinary point. Transport of universal integrality uses composition of coefficient automorphisms. No automorphism is applied to analytic limits or paths.

### Local scalar criteria

Each eligible tuple may use its own finite family of loops detecting the whole character in that rank. The readings are ordinary return traces of the coefficient equation in the identity frame. The loops can stay fixed geometrically as nearby poles move. The condition on a nearby tuple requires only quantitative separation on the original arithmetic closure. This makes it an actual simultaneous conjugate. It does **not** require a variation over the new coefficients. Assuming such realizability with integral monodromy would already imply the integrality being investigated.

In `integral_iff_local` the closure of nearby separated readings for each loop must fail to fill a disk about the central reading. In `integral_iff_real` they need only be real. Either version together with `AlgebraicIsolatedPoles` is equivalent to `TubeModel.IntegralConjugateTraces`.

### Algebraic coefficient samples

`integral_iff_algebraic_samples` asks for realness of the detecting traces only at nearby algebraic tuples satisfying all algebraic-coefficient relations of each eligible center. The algebraic specializations are dense, so continuity supplies realness throughout the local arithmetic closure.

Dropping the separation requirement on the **center** gives `integral_iff_samples`, which dispenses with the isolated-pole premise. The new `UniversalSampleTest` checks one chosen realization for each of the finitely many moving characters at each fixed normalized puncture set of transcendence degree at least two and rank. It tests only realness for finitely many ordinary loop traces at nearby algebraic specializations of the unmarked coefficients. The center may be transcendental. The sample equations need not come with variations. Realness here remains an open assertion. Density alone does not confer positivity, integrality or a Hodge structure on a specialization.

The global version uses one countable set `arithmeticValues` across all ranks and lines. Include the full spectra at algebraic coefficient tuples on smooth arithmetic models of the unmarked data of the indicated normalized equations. The complex center still has a polarized realization. No variation is required at the algebraic specializations. `countable_arithmeticValues` uses the countability of all finite algebraic tuples, ordinary marks in the natural numbers and finite generation of each ordinary fundamental group. The conditions selecting which models to include remain non-effective.

By [`integral_iff_arithmeticValues_real`](ZilberPink/SeparatedSpectrumGlobal.lean), all conjugate traces are integral if and only if every element of this one set is real. By `integral_of_omission` it even suffices for its closure to contain no neighborhood of any integer. Countability does not imply this property of the closure.

### One-sided real increments

The central reading $m$ of each loop is an integer. `integral_iff_algebraic_interval` requires algebraicity only for nearby separated readings lying in the **open real interval** $(m,m+1)$. It imposes no degree or height estimate and makes no demand on nonreal readings. More generally, `integral_iff_interval` asks that the positive increments attainable near the tuple miss a set of positive Lebesgue outer measure in every sufficiently short initial interval. A countable set of possible readings in $(m,m+1)$ suffices.

For a scalar that varies along the arithmetic closure, a holomorphic arc through the center gives increment $z^n$ after reparametrization. Central separation supplies a lower bound for the value at zero of each nontrivial polynomial test on that arc. The sublevel disk estimates and Borel–Cantelli give separation at almost every small real argument. The power map sends null sets to null sets, so the possible positive increments contain almost every point of a short interval. Thus the one-sided test forces local constancy of each detecting trace. The spectrum propagation theorem extends the conclusion along the arithmetic model and to every ordinary mark.

`integral_iff_finite` reduces the one-sided test to one chosen eligible equation and ordinary point per representative, from a finite set of representatives at each fixed puncture set and rank. There is no uniform bound on the size of these lists or the number of puncture sets or ranks.

### Infinitesimal version

[`integral_iff_tangent`](ZilberPink/SeparatedSpectrumTangents.lean) tests `SolvableTangents` at the same kind of line, rank and variation but only uses separation on the ordered punctures and on the bare denominator and numerator coordinates of the equation, separately. The corrections are polynomial. The directions to be corrected are the common kernel of the differentials of the algebraic-coefficient relations on the bare tuple. Neither Hodge flag coordinates nor a Betti comparison matrix occur in this tangent space.

The separated-center criteria leave open the isolated-pole assertion and their respective arithmetic tests. The analytic Zilber–Pink reduction still uses the rational point test.

## Real punctures and finitely many tests across all ranks

In `ZilberPink.ScottMotion.RealSites`, [`integral_iff_finiteLists`](ZilberPink/SpectrumCoverFinite.lean) tests the open universal conjugate trace assertion using a finite list of systems **across all ranks** for each finite set $P$ of punctures. A nonempty list requires $0,1\in P$ and every other puncture to be a real transcendental number in $(0,1)$. At least two punctures must be algebraically independent. A system of rank $s$ occurs precisely when it belongs to the previously selected moving list at $(P,s)$ and

$$
x<\frac{y}{1+s}\qquad (x,y\in P,\ x<y).
$$

In particular any interior puncture $x$ forces $1+s<1/x$. The test asks for `SeparatedSpectrum.HasRealSamples` at the ordinary default mark of each listed variation. This checks realness of finitely many ordinary loop traces at nearby algebraic specializations of one normalized equation. Both the original equations and their specializations can have complex coefficients. The specializations may also have nonreal punctures. The lists are non-effective, and there remain infinitely many possible configurations and specializations.

The [rank-dependent test](ZilberPink/SpectrumCoverRank.lean) also allows any fixed lower bound on the transcendence degree of $P$ and thresholds $c(|P|)/(1+s)^d$ for any positive function $c$ and positive integer $d$. More general thresholds satisfy [`Admissible`](ZilberPink/SpectrumCoverDecay.lean). The finite-list conclusion uses the inverse powers. This separation of real sites concerns their relative positions. It requires no arithmetic lower bound on polynomial values.

For the proof, [any regular finite covering](ZilberPink/SpectrumCoverTransfer.lean) of punctured lines preserves the universal test in both directions. The representation on the covering line embeds as one sheet in the pullback of its direct image. Thus a positive-degree polynomial carrying the original sites and critical points into a new puncture set [transfers the universal implication](ZilberPink/SpectrumCoverPolynomial.lean) by deleting the remaining preimages. Repeated application of $(z-\operatorname{Re}a)^2$ for a nonreal site $a$ makes all sites real. A Belyi polynomial compresses the algebraic sites and its own critical values into $\{0,1\}$. Squaring, $t/(1+t)$ and $4t(1-t)$ bring the sites into the closed unit interval with no additional algebraic sites. One can delete arbitrarily many independent interior points. Finally the power map $t\mapsto t^n$ decreases the ratio of each pair of positive sites exponentially. Its [direct image](ZilberPink/SpectrumCoverDegree.lean) costs at most $nr$ in lattice rank for a system of rank $r$, and the moving adjoint has rank at most $(nr)^2$. This balance proves the rank-dependent criterion. It does not settle the realness assertion.

One finite certificate criterion is [`integral_iff_primitiveCertificates`](ZilberPink/SpectrumCoverIrreducible.lean). Use the same constraints on the real sites and the rank, but take the [finite representatives](ZilberPink/PrimitiveMotionList.lean) for **rationally irreducible** moving systems of ranks $3$, $6$ or $s\ge 8$. This gives the [finite list](ZilberPink/SpectrumCoverPrimitive.lean) `primitiveList P`. The monodromy dimension equals the lattice rank of each item. Rational irreducibility excludes proper nonzero invariant subspaces defined over $\mathbb Q$. Complex irreducibility is unnecessary. The lower ranks considered when decomposing a moving system satisfy the same spacing condition, since it gets weaker at lower rank.

For each item take [one chosen normalized equation](ZilberPink/SpectrumCoverCertificates.lean). Its splitting indices satisfy $|d_i|\le s(3|P|+2)$. The open assertion `PrimitiveCertificates` asks for a finite [rank certificate](CERTIFICATES.md) for that equation. By `EquationChoice.certificate_iff` any such choice works. Equivalently, `integral_iff_primitiveSamples` uses nearby algebraic specializations of the irreducible representatives. The profile bound imposes no degree or height bound on the polynomial relations in a certificate. `analyticZilberPink_iff_rational_of_primitiveCertificates` reduces the analytic conjecture to `RationalPointTest` under `PrimitiveCertificates`.

## Finitely many realized centers for each arithmetic closure

[`RealSites.PoleData.integral_iff_certificates`](ZilberPink/PoleSpectrumConclusion.lean) makes the preceding test countable. It uses ordered real sites. A distinguished subset lists the true punctures of the variation. The other sites encode coefficients and are ordinary points of the original equation. In particular this is a test on **augmented** configurations. The number of auxiliary sites can grow with the equation.

Every complex numerator coefficient can be decoded from eight positive sites using the fixed formula

$$
\frac{a}{b^2}-\frac{c}{d^2}
+ i\left(\frac{e}{f^2}-\frac{g}{h^2}\right).
$$

[Each positive ratio](ZilberPink/PoleSpectrumRatios.lean) can be realized using two new, sufficiently small, real transcendental sites. All sites still satisfy the rank-dependent spacing constraint. The denominator is the product of the linear factors at the distinguished punctures. For a tuple of length $n$ the [construction](ZilberPink/PoleSpectrumConstruct.lean) ensures that the rank is at most $n$ and each numerator polynomial has degree less than $n$. Only finitely many choices of rank, subset and coordinate indices remain. No comparison frame or Hodge filtration is encoded by the extra sites.

There are countably many affine Zariski closures of tuples over the algebraic numbers. For each closure and each [eligible pattern](ZilberPink/PoleSpectrumCases.lean), choose one tuple with that exact closure decoding the chosen normalized equation of a member of the irreducible list on its true punctures. Test its finite rank certificate. Thus only finitely many genuinely realized centers are used per closure, even across all ranks. Two tuples with identical closures are simultaneous conjugates over the algebraic numbers. The rational decoder commutes with this action, so [integrality over all conjugates](ZilberPink/PoleSpectrumEquation.lean) is invariant for each pattern. For a separate specialization theorem on the equation coefficients themselves, including collisions, see [the integer certificate guide](CERTIFICATES.md#specialization-even-at-a-collision).

Alternatively, `integral_iff_oneCenter` tests all eligible patterns at **one** tuple with the exact closure, using ordinary trace integrality for every conjugate of each decoded equation. The common tuple need not realize all the variations. Neither version gives an effective way to recognize eligible patterns, select realized centers, find the certificates or determine the arithmetic closure of the original punctures together with the auxiliary data. The assertion that the certificates exist remains open.

## Arithmetic comparison through rational maps

The [naturality theorem](ZilberPink/GaloisFunctionAction.lean) compares the arithmetic actions on the profinite fundamental groups of two marked punctured planes. For a rational function regular off the source punctures and avoiding the target punctures, the induced homomorphism commutes with any common field automorphism preserving both pointed planes and the two coefficient polynomials. The proof [pulls back each finite covering](ZilberPink/GaloisFunctionModel.lean) and multiplies its coordinates by a common power of the denominator to preserve polynomial growth. It does not apply a discontinuous field automorphism to a topological path.

[The character comparison](ZilberPink/GaloisFunctionDiagram.lean) permits extra algebraic punctures on both planes. Let two rational functions over the algebraic numbers map the smaller planes into a third, taking algebraic marks to the same value. All punctures must be algebraic. Suppose the second map is a finite covering. For some fixed positive integer $k$, the two integral variations must give equal ordinary traces on the $k$-th powers of every pair of loops with the same image in the third fundamental group. Finiteness of the Galois orbit of the second dyadic character then implies finiteness for the first, on the original planes. The ranks may differ.

The [power comparison](ZilberPink/GaloisFunctionCompare.lean) uses the factorial of the subgroup index to lift a fixed power of every loop. Density and compactness extend the comparison to the completions. Injectivity on the covering side makes those lifts unique. [Finite orbit](ZilberPink/GaloisFunctionStable.lean) means that an open Galois subgroup fixes the entire character. The [power trace theorem](ZilberPink/PowerTraceVariation.lean) recovers finiteness for the original character. This is an alternative route to an arithmetic input in [§§2–4](../main.tex) for systems admitting the indicated ordinary comparison. It supplies no general estimate comparing complex energies with dyadic residues.

## Rank two on any line with algebraic punctures

[Finite dyadic trace orbit](ZilberPink/EllipticDyadicRank.lean) holds for **every** integral polarized variation of rank at most two on $\mathbb C\setminus P$ with $P$ finite and algebraic, at any algebraic basepoint. The weight, filtration indices and number of punctures are unrestricted. This gives the [Hodge return test](ZilberPink/WeilResidueArithmetic.lean). [The two arithmetic conclusions](ZilberPink/EllipticDyadicAdjoint.lean) for each moving adjoint are its dyadic extension at finite index and a filtered differential equation with bracket defined over the algebraic numbers. They apply also in higher rank when, on a finite-index subgroup of ordinary loops, the character belongs to the algebra generated by matrix entries and inverse matrix entries of such rank-at-most-two systems. A virtual tensor subquotient suffices. These statements do not identify complex monodromy with a prescribed Galois translate.

The proof separates two cases. Zero period gives finite monodromy. Otherwise a Tate shift and a lattice change yield an elliptic atlas with the same loop traces. Its [modular function](ZilberPink/ModularDescentScalar.lean) is rational with algebraic coefficients. After removing critical points and the preimages of the branch values of the Legendre $j$-function, the [Legendre side](ZilberPink/EllipticDyadicCover.lean) is a finite covering. At an algebraic ordinary center the two equations [realize the same varying projective row](ZilberPink/EllipticDyadicPaired.lean) over a local inverse branch of $j$. Paired paths have the same projected path, along which analytic continuation is unique. Their return matrices in suitable frames agree up to a scalar. Polarization makes the squares of their determinants one, so [fourth powers have equal traces](ZilberPink/EllipticDyadicCompare.lean). The [comparison through a covering](ZilberPink/GaloisFunctionDiagram.lean) now applies to the [thrice punctured sphere](ZilberPink/FrickeHodge.lean).

The [change of basepoint theorem](ZilberPink/GaloisMarkAction.lean) applies to arbitrary ranks and complex punctures. If the same field automorphism preserves the punctures and fixes both marks, path transport intertwines its two actions up to a **single inner conjugation** on the profinite fundamental group. For any finite list of conjugated covering pairs, a connected normal covering dominates their marked target sheets. The proof [finds a common path correction](ZilberPink/GaloisMarkLift.lean) there and uses compactness to obtain one correction for all pairs. As trace is invariant under conjugation, [the finite-orbit conclusion](ZilberPink/GaloisMarkCharacter.lean) applies also at marks deleted in the comparison.

This gives the arithmetic tests of [§§2–5](../main.tex) in this range by a modular argument. Neither a rigidity index nor a finite braid orbit is assumed. The argument does not establish the general arithmetic energy comparison.

## The same three-point tests for two arithmetic questions

Fix **one** algebraic mark on $\mathbb C\setminus\{0,1\}$. [One finite list per rank](ZilberPink/DyadicPullCriterion.lean) suffices separately for the two questions on [arithmetic lines in §§2–5](../main.tex). Passing the ordinary tests on the lists is equivalent to existence of a filtered moving connection with bracket over the algebraic numbers for every integral variation on every line with algebraic punctures. Passing the [Hodge return tests](ZilberPink/WeilResidueArithmetic.lean) is equivalent to finiteness of every such dyadic character orbit at every algebraic mark. The latter supplies the dyadic adjoint extension at finite index also on a smooth arithmetic covering curve with its specified projection. The two tests use the same representatives. There is no implication here that passing one test gives the other.

[The bounded statement](ZilberPink/DyadicPullPrimitive.lean) uses lists up to $N$ for systems on the three-point line of monodromy Lie dimension at most $N$, with no bound on their original ranks. Every list entry is an actual moving adjoint of weight zero with rationally irreducible monodromy, full monodromy Lie algebra and period rank one. Its rank equals its monodromy Lie dimension. The [remaining ranks and conditions](ZilberPink/FrickeIdealResidual.lean) are rank $6$ or at least $8$, failure of the invariant small-ideal criterion for a presenting system, and $\sum_i\operatorname{rank}(M_i-1)>2r$ for every meridian circuit of the tested system of rank $r$. [Induction](ZilberPink/DyadicPullPartition.lean) uses complementary invariant rational subspaces, additivity of characters and the original-to-moving trace equivalence. Finite character representatives exist at each rank. No effective enumeration or uniform cap on the ranks is asserted.

On a line with different algebraic punctures, enlarge the puncture set to obtain a polynomial [Belyi covering](ZilberPink/DyadicPullBelyi.lean) of the three-point line. For a given covering of degree $d$ and original rank $r$, [lists through rank $(dr)^2$](ZilberPink/DyadicPullDegree.lean) suffice. The direct image has rank at most $dr$, and the pullback of that image contains the restricted original representation.

The [pullback theorem](ZilberPink/DyadicPullRegular.lean) preserves and reflects finite dyadic trace orbit for **every nonconstant regular map** between two lines with algebraic punctures. The algebraic marks may be chosen independently. When the target omits at least two finite points, the [map automatically admits algebraic coefficients](ZilberPink/DyadicPullOmitted.lean). For each omitted value the numerator of the corresponding difference has roots only among the source punctures. Comparing the two differences under automorphisms fixing all algebraic numbers removes the scalar ambiguity. With fewer punctures the target has constant periods. In the nonconstant case [finite index](ZilberPink/DyadicPullLoop.lean) supplies lifts of one fixed power of every completed loop. Galois equivariance and change of mark then give the result by [power traces](ZilberPink/DyadicPullCharacter.lean). The [joint pullback statement](ZilberPink/DyadicPullInduced.lean) also uses the ordinary conjugate-spectrum theorem.

These reductions do not prove that the remaining representatives pass either test or that an arithmetic transport has the comparison with ordinary energy required in the manuscript.

## Rank three in a split integral marking

[SpinSquareSpectrum.lean](ZilberPink/SpinSquareSpectrum.lean) proves integral traces of all ordinary conjugate returns, as well as existence of a moving loop realization, for a class of rank-three variations on **arbitrary complex punctured lines**. It suffices for the polarization at one point to have

$$
 Q(v,v) = c (v_0v_2-v_1^2),\qquad c\ne 0 .
$$

One can also use a different polarization and lattice, provided they satisfy [ReferenceLattice](ZilberPink/ReferenceLattice.lean) and give this formula in the new integral basis. The input is a condition on a ternary quadratic form. There is no rank-two system or character identity to supply.

[Integral isometries](ZilberPink/SpinSquareIsometry.lean) in this marking are symmetric squares of unimodular matrices up to sign. The proof uses the primitive rays of the conic. An [adapted holomorphic frame](ZilberPink/SpinSquareLocal.lean) gives a nowhere vanishing top column, multiplied by the determinant of the frame to account for the determinant twist. Its line lies on the conic and is nonreal by polarization. After orienting each patch, holomorphic square roots give vectors with slopes in the upper half-plane. These vectors select unique integral transitions of determinant one, with the cocycle identity on triple overlaps. This constructs an [actual rank-two integral variation](ZilberPink/SpinSquareAtlas.lean). On every path its symmetric-square transport agrees with the original transport twisted by the determinant, in the corresponding oriented markings. Squaring a loop removes the twist. The result follows from the [rank-two theorem](ZilberPink/EllipticMotionConclusion.lean) and the [power trace criterion](ZilberPink/TensorMotionConclusion.lean).

The split integral marking is a restriction. An arbitrary indefinite rational ternary form may have no rational null ray. Even with null rays, a rational basis putting the form in these coordinates need not preserve an integral monodromy lattice. The [proof using the null conic](#ordinary-conjugate-traces-in-rank-three) treats the ordinary trace question without this restriction.

Audit names under `ZilberPink.Fuchsian.SpinSquare` include `Isometry.decompose`, `SplitForm.top`, `exists_roots`, `Roots.atlas`, `Roots.transport`, `Roots.trace_square`, `Roots.character`, `omits_of_lattice`, `omits_of_splitForm`, `integral_spectra`, and `realization`.

## An unconditional case with unipotent meridians

Given a rank-three integral variation on $\mathbb C \setminus P$, fix a [generating circuit](ZilberPink/ScottGenerators.lean) of meridians for $P$ and infinity. Omit any one place. If the return matrices at the remaining places are unipotent, [ordinary conjugate traces are integral](ZilberPink/SpinLiftMeridians.lean), and a moving loop realization exists. There is no restriction on the number or arithmetic nature of the punctures. In fact one may test unipotence of $T(A)=\det(A)A$, allowing a sign. The circuit can omit one place because the partial products start and finish at the identity and generate the fundamental group.

Another sufficient test is that the polarization has a nonzero rational null vector and $1+\operatorname{tr}(T(A))$ is a **nonzero** rational square on a generating set. This also allows some matrices that are not unipotent up to sign. In the unipotent test the null vector is automatic whenever some $T(A)$ is nonidentity. Indeed $T(A)-1$ then has a nonzero rational vector in both its kernel and its image. Isometry forces this vector to be null. If every tested $T(A)$ is the identity the monodromy group is finite.

The null vector yields [rational split coordinates](ZilberPink/SpinLiftForm.lean). A special orthogonal matrix in these coordinates is the symmetric square of a complex matrix $B$ of determinant one. The trace test ensures $\operatorname{tr}(B)$ is rational and nonzero. A [matrix identity](ZilberPink/SpinLiftTrace.lean) expresses $2\operatorname{tr}(B)B$ in the entries of the symmetric square. This gives rational lifts for the generators. By [commensurability](ZilberPink/SpinLiftLattice.lean), the lifts preserve a common lattice. Its symmetric square gives a new integral marking of the entire original system in which the polarization has the required split form. No choice of lifts compatible with group relations is needed at this step. The [root charts](ZilberPink/SpinSquareAtlas.lean) supply compatible integral transitions.

The square test need only hold for generators. It is not asserted for all quasi-unipotent matrices. The [proof using the null conic](#ordinary-conjugate-traces-in-rank-three) treats the ordinary trace question without this restriction.

Audit names under `ZilberPink.Fuchsian.SpinSquare` include `Standard.rational_lift`, `exists_integral_basis`, `Isotropic.coordinates`, `exists_split_lattice`, `isotropic_of_unipotent`, `omits_of_generators`, `omits_of_projective_unipotents`, `omits_of_square_meridians`, `omits_of_unipotent_meridians`, `integral_spectra_of_meridians`, and `realization_of_meridians`. Also see `ZilberPink.Coordinates.Variation.closure_meridians_except`.
