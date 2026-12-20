# Conjugate traces on a complex punctured line

The traces here come from ordinary analytic continuation **after** conjugating the coefficients of the differential equation. One automorphism of $\mathbb C$ fixing $\overline{\mathbb Q}$ pointwise acts simultaneously on the coefficients and the punctures. Integrality means that all return **traces** lie in $\mathbb Z$. The return matrices in the identity frame are not asserted to have integer entries. The universal integrality assertion is open. This page gives the proved cases and sharper tests for the [conditional Zilber–Pink deduction](CERTIFICATES.md).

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
