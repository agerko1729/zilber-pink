# An open trace criterion for complex parameters

See [arithmetic connections on covering curves](CONNECTIONS.md) for a proved sufficient condition for integral conjugate traces and an equivalent test on the original equations.

The [remaining ordinary trace tests](SPECTRA.md#ordinary-conjugate-spectra-for-permuted-three-dimensional-ideals) involve primitive moving systems with no rational simple ideal of dimension three. In rank six any remaining system has a real quadratic multiplier. The other possible ranks are at least eight.

See [the conditional theorem and its three open hypotheses](CERTIFICATES.md) and [the trace results for rank two and tensor subquotients](SPECTRA.md).

[ProjectionMotionCriterion](ZilberPink/ProjectionMotionCriterion.lean) proves
$$
  \texttt{IntegralConjugateTraces}
  \ \Longrightarrow\
  \bigl(\texttt{AnalyticZilberPink}\ \Longleftrightarrow\ \texttt{RationalPointTest}\bigr).
$$
**Both the trace criterion and the [rational point test](POINTS.md) remain open in Lean.** This deduction is one route to the conjecture. The converse implication from Zilber–Pink to the trace criterion is not asserted.

## The trace criterion

Take any finite $P\subset\mathbb C$ and a polarizable pure integral variation of any rank on $\mathbb C\setminus P$. Use a normalized logarithmic equation $U'=A(z)U$ on a split bundle on the sphere realizing its flat connection. Given $\sigma\in\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$, conjugate the **coefficients** of the equation. On $\mathbb C\setminus\sigma(P)$ compute analytic continuation for this new equation, from the identity matrix at an ordinary point. The criterion requires the trace of the return on **every closed loop** to lie in $\mathbb Z$. It does not apply $\sigma$ to an integral, a path or a convergent series.

In [the Lean statement](ZilberPink/ProjectionMotionCriterion.lean) the quantifiers include every such equation, automorphism and ordinary point. It suffices to use one normalized equation per variation. The unknown assertion concerns the conjugate connection. Integrality of the given variation already gives the trace condition for the identity automorphism.

Lean proves the following equivalences without assuming any of these assertions.

| Statement | Declaration in [ProjectionMotionCriterion](ZilberPink/ProjectionMotionCriterion.lean) |
|---|---|
| The [exceptional trace test](ISOLATION.md) holds exactly when all conjugated loop traces are integral | `traceTest_iff_integral` |
| It holds exactly when every punctured plane passes the omission test | `traceTest_iff_all` |
| It holds exactly when every finite configuration has some arithmetic model with a nonexceptional center | `traceTest_iff_no_exceptional` |

An exceptional center is defined using deficient projection ranks on **all auxiliary presentations**, even presentations of variations on other planes. Exceptionality is not a property of one particular monodromy group. For a line with [algebraic deleted points](ZilberPink/MotionSpectrumFixed.lean), omission for a single variation is equivalent to descent of its unfiltered connection to the algebraic numbers.

## Why the equivalences hold

1. For one variation and an algebraic ordinary point, the omission test gives simultaneous near-identity alignment of the ordinary returns in an arithmetic chart. A finite generating alphabet represents the entire unframed spectrum of traces by [words](ZilberPink/MotionSpectrumWord.lean). Every nearby specialization has the same set of values. On the [connected model](ZilberPink/MotionSpectrumModel.lean) of the presentation, local words have holomorphic traces. Membership in a fixed countable spectrum on an open set forces each such holomorphic function to be constant. [Continuation](ZilberPink/MotionSpectrumContinuation.lean) gives equality of spectra on the whole model, including every conjugate. Integer values imply countability and hence omission. This argument gives equality of sets. The additional comparison of fundamental groups is described below.
2. If all variations pass, [change the initial frame](ZilberPink/ProjectionMotionFrame.lean) at nearby specializations to make returns integral. [Recover the joint level](ZilberPink/IntegralCentersRecover.lean) of the returns and polarization, leaving the coefficients fixed. Its projected patch must have dimension at least that of the arithmetic locus of **any selected subtuple**. Indeed a local analytic section of the coordinate projection gives an analytic left inverse through the patch. A [deficient tuple](ZilberPink/ProjectionMotionLow.lean) therefore cannot project to the center of full arithmetic dimension. Applying this to the ordered poles rules out [universal exceptionality](ZilberPink/ProjectionMotionExceptional.lean).
3. Conversely put **all unmarked values of one equation** in a finite set. A nonexceptional model of this set supplies a full auxiliary projection for a second presentation of the same variation. Lift the first presentation together with a rational change of frame. [Specialization](ZilberPink/IsolationTransferLift.lean) preserves horizontality, equality of deleted sets and every coincidence of entries. [Transferring integral frames back](ZilberPink/ProjectionMotionIntegral.lean) now realizes each nearby prescribed specialization of the first tuple with integral returns. The [spectrum argument](ZilberPink/ProjectionMotionOmission.lean) applies again.
4. If even one universally exceptional configuration exists, every larger configuration is exceptional. Enlarge it to contain any given finite set, zero, one and two algebraically independent numbers. The exceptional trace test would then apply there. [Restriction](ZilberPink/MotionRestrictionExceptional.lean) would give omission on every plane, contradicting step 2. If no exceptional configuration exists, the exceptional test is vacuous and step 3 still gives the universal test.

## An equivalent first-order test

For one normalized realization [`integralSpectra_iff_solvable`](ZilberPink/TangentMotionCriterion.lean) equates the integer trace condition on **all conjugates** with the following test at the **original equation**. Write $\ell=|P|$ and $d_i$ for the splitting degrees. Put
$$
\Delta(z)=\prod_{p\in P}(z-p),\qquad A=N/\Delta.
$$
Use the coefficients of $\Delta$ and $N$ as one complex tuple $u$. The allowed degrees are $\ell$ for $\Delta$ and $\ell-1+d_i-d_j$ for $N_{ij}$. Entries with negative bounds vanish. Define
$$
T_u=\bigcap_{\substack{f\in\overline{\mathbb Q}[X_1,\ldots,X_m]\\ f(u)=0}}\ker df_u .
$$
Here $m$ denotes the number of coordinates. For every pair $(\dot\Delta,\dot N)$ of coefficient velocities in $T_u$, require a polynomial matrix $Q$ satisfying
$$
\Delta Q'-\Delta'Q-(NQ-QN)=\Delta\dot N-\dot\Delta N,\qquad
\deg Q_{ij}\le\ell+d_i-d_j
$$
with the same convention for negative bounds. The prime means differentiation with respect to $z$. No value of $Q$ at a mark is prescribed. This is [`SolvableTangents`](ZilberPink/TangentMotionEntries.lean). For given $T_u$ it is finite linear algebra. **Computing $T_u$ itself requires the arithmetic relations of the actual coefficients.** No algorithm to determine them from complex approximations and no proof of solvability for all integral variations are given.

Here is why a test at one point suffices.

* The [polynomial system](ZilberPink/TangentMotionPolynomial.lean) computes the differential kernel of the finite tuple of framed loop returns. Its framed version requires $Q(x)=\Delta(x)\dot L L^{-1}$. In a chart with freely variable marking slots, [every initial velocity](ZilberPink/TangentMotionFrame.lean) is available. Taking $\dot L=Q(x)L/\Delta(x)$ removes this equation.
* The [arithmetic tangent space](ZilberPink/ZOTangent.lean) is exactly the image of the chart differential. It [commutes with coordinate projection](ZilberPink/TangentMotionProjection.lean) because the projection has a local analytic section on the arithmetic relation locus. This [removes](ZilberPink/TangentMotionBare.lean) the flag, polarization, auxiliary parameters and marking from the test. A [polynomial adapted frame](ZilberPink/NormalizedFlag.lean) exists for each normalized realization, so it is unnecessary to prescribe a preferred equation.
* On the arithmetic chart the kernel and its projections have [locally constant ranks](LEAVES.md#from-kernels-to-leaves). Surjectivity on the unmarked tangent space therefore [integrates to a section](ZilberPink/TangentMotionSection.lean) of the level of constant returns over the whole local coefficient locus. [Correcting the polarization](ZilberPink/GaugeFamilyCorrect.lean) leaves the coefficients unchanged. The spectrum argument gives the trace condition. Conversely, the trace condition gives the full rank inequality in step 2 above. The corresponding analytic section differentiates to supply all the required velocities.

[`infinitesimalTest_iff_integral`](ZilberPink/TangentMotionCriterion.lean) quantifies this equivalence over all finite configurations, ranks, splitting types and normalized realizations. The proof of the equivalence has no hypothesis about arithmetic descent of the given connection.

## Isolated coefficients

Let $I$ be the [countable set of all unmarked entries](RIGIDITY.md#isolated-coefficients-and-deleted-points) of isolated normalized polarized presentations at algebraic ordinary marks. Every configuration containing a transcendental member of $I$ is universally exceptional. Indeed the [change of frame](ZilberPink/IsolationTransferFixed.lean) forces this shared scalar to be constant on a nearby Betti level of any other presentation of the same variation. A full auxiliary projection would let the scalar specialize to an algebraic number on that level.

For a configuration of transcendence degree at most one the [converse](ZilberPink/IsolationTransferCriterion.lean) holds. The deficient projection has rank zero. Approximation along its level by isolated presentations keeps all the projected coordinates unchanged. In particular, `AlgebraicIsolatedPoles` is equivalent to the absence of universally exceptional **singletons**. The auxiliary test for a singleton can involve a variation with many poles. The integral trace criterion implies `AlgebraicIsolatedPoles` and [three-point connection descent](ZilberPink/RigidDataPoles.lean).

## A single comparison on the ordinary fundamental group

Let $P$ be a finite set of complex punctures, $V$ an integral polarized variation on its complement, and $x$ any ordinary point. Use any normalized split realization of the connection. A [slide](ZilberPink/MeridianOrbitSlide.lean) is a plane homeomorphism mapping the sites and the mark to those of the target. It acts by a translation near each site and by the identity near infinity.

[CharacterSlideComparison](ZilberPink/CharacterSlideComparison.lean) proves that each of the following is equivalent to the disk omission test for $V$.

- For each ordinary loop, the traces obtained by conjugating the connection by automorphisms fixing the algebraic numbers and moving the loop by all compatible slides form a countable set.
- Every such trace is algebraic.
- For each such automorphism $\sigma$, there exist one slide taking each site and the mark to their respective images under $\sigma$, and one invertible complex matrix intertwining the resulting representations on the **entire ordinary fundamental group**.

To recover the last assertion, the [continuation argument](ZilberPink/CharacterSlideContinuation.lean) propagates the unmarked integral spectrum along a connected arithmetic model. Integer traces vary continuously on a finite character test as the sites move locally. Hence the joint character is locally constant up to slides. [Moving the mark](ZilberPink/CharacterSlideMark.lean) removes the algebraicity restriction on it. Semisimplicity and equality of matrix spans give the intertwiner. This argument gives no distinguished slide, integral intertwiner, or identification with a specified action on the profinite completion.

## Finiteness under all slides

The [Legendre example](SPECTRA.md#an-arithmetic-system-with-infinitely-many-characters-under-pure-slides) disproves finiteness in this full configuration space even for an integral rank-two system with an arithmetic connection. The arithmetic criterion uses a choice of slide for each conjugate.

Under disk omission, [the set of whole characters](ZilberPink/CharacterSlideOrbit.lean) obtained at **each** conjugate equals the original orbit under slides fixing every puncture individually. [CharacterSlideGroup](ZilberPink/CharacterSlideGroup.lean) proves that the union over all conjugates is finite exactly when disk omission holds and every single such slide gives finitely many traces on every loop under its nonnegative powers. For an infinite integral orbit, [dyadic congruences](ZilberPink/CharacterSlideCyclic.lean) detect infinitely many values on one word of length at most $2r^2$ under powers of one automorphism. [CharacterSlideCriteria](ZilberPink/CharacterSlideCriteria.lean) bounds a finite character set and proves it is a singleton under physical rigidity. [Scott's Lie centralizer inequality](ZilberPink/CharacterSlideScott.lean) gives finiteness regardless of the punctures.

The [Alexander isotopy](ZilberPink/CharacterSlideAlexander.lean) realizes each site-fixing slide in the [full ordered configuration family](ZilberPink/CharacterSlideUniversal.lean) with fixed mark. The cyclic condition is equivalent to [extension of the moving adjoint representation](ZilberPink/CharacterSlideVertical.lean) to a finite-index subgroup of the total fundamental group containing the fiber group, with a possibly changed integral lattice. It implies such extension in [any pointed family](ZilberPink/CharacterSlideFamilies.lean). The condition holds [outside one meagre set of ordered configurations](ZilberPink/CharacterSlideGeneric.lean) simultaneously in every rank, and for [at most two finite punctures](ZilberPink/CharacterSlideTwo.lean) the original orbit is a singleton. The meagre set comes from the analytic projections defining `lowTuples`. It has no asserted algebraic characterization.

[CharacterSlideTest](ZilberPink/CharacterSlideTest.lean) applies these facts to the remaining arithmetic question. For two finite punctures, agreement of **all** conjugated ordinary characters with the original one for every variation is equivalent to `ThreePointConnections`. General arithmetic descent of the connections remains open.

### Moving adjoints and ordinary conjugate characters

Choose any monodromy splitting of an integral variation on a punctured line and normalized logarithmic realizations of the original and moving systems. The ordinary base point $x$ and the marking of the splitting may differ. [`AdjointMotion.countableTraces_iff`](ZilberPink/AdjointMotionEquivalence.lean) equates the countable moving trace test for the two systems. The file includes the analogous equivalences for algebraic trace values and for finiteness of the entire set of characters. In each case [the comparison set](ZilberPink/AdjointMotionCharacters.lean) uses all complex automorphisms fixing the algebraic numbers and all based slides agreeing with the automorphism at the punctures. A character records the trace on the whole ordinary fundamental group. A finite list of paths detects this function. No centralizer inequality, irreducibility, or algebraicity of the ordinary point or punctures is required for these equivalences.

Here is the finite ambiguity underlying the comparison. In the [marking of the splitting](ZilberPink/AdjointMotionMark.lean) the two return matrices $A,B$ belong to the original algebraic monodromy group and the moving bracket group respectively. Conjugation by $A$ acts as $B$ on the moving Lie algebra. Given the traces of powers $1,\ldots,\operatorname{size}(B)$ of $B$, [only finitely many values of the trace of $A$](ZilberPink/AdjointMotionUniform.lean) are possible. The reverse statement holds with the powers $1,\ldots,\operatorname{size}(A)$ of $A$. Each bound is uniform in the values of the input traces for the fixed splitting. Neither statement singles out one of those possibilities.

First, [Jordan chains and interpolation](ZilberPink/AdjointMotionMoments.lean) show that a field derivation killing the power traces differentiates the matrix by a commutator. [Projection using the Killing form](ZilberPink/AdjointMotionComparison.lean) then gives zero derivative of the original trace. In the reverse direction the moving eigenvalues are [ratios](ZilberPink/AdjointMotionRatios.lean) of original eigenvalues. This gives algebraic output whenever the input traces are algebraic. Second, the joint relation on power traces and one scalar is [constructible](ZilberPink/AdjointMotionExpressions.lean) and invariant under arithmetic automorphisms. An infinite line fiber would be cofinite. The existence of such a fiber with a specified number of exceptions is itself an invariant constructible condition, hence would hold at algebraic inputs. The output there is countable, a contradiction. The polynomial tests give a [uniform bound](ZilberPink/AdjointMotionFibers.lean) on the remaining finite fibers. Applying this argument to powers of each group element gives the [two-way character tests](ZilberPink/AdjointMotionFamily.lean).

### Scott's centralizer test on the original variation

For a based generating meridian circuit with original Betti matrices $T_i$, let $\mathfrak h$ be the complex Lie algebra of algebraic monodromy in the marking at the ordinary point. [`ScottLog.criterion`](ZilberPink/ScottLogCriterion.lean) gives `AlgebraicMotion` for a normalized logarithmic realization of the **original** variation if

$$
\sum_i\left(\dim\mathfrak h-\dim\{X\in\mathfrak h:T_i X=XT_i\}\right)\le 2\dim\mathfrak h .
$$

No irreducibility of the original representation or algebraicity of the punctures is needed. [`lieCodim_eq_rank`](ZilberPink/AdjointMeridianLie.lean) equates each summand with the rank of the corresponding moving adjoint matrix minus the identity. The criterion does require the numerical inequality.

For every derivation $\delta$ of $\mathbf C$ over the algebraic numbers and every matrix $T$ in a rational group, [`logMatrix_mem`](ZilberPink/ScottLogLie.lean) puts $\delta(T)T^{-1}$ in the group's arc Lie algebra. Its proof compares the derivative on tensor coordinates with a real matrix curve through $T$ and differentiates the integral line test. A [horizontal comparison](ZilberPink/ScottLogHorizontal.lean) of two systems conjugates to a horizontal comparison over the moved punctures. Consequently [paired returns](ZilberPink/ScottLogFlat.lean) act on the moving Lie algebra by conjugation, including when the ordinary point moves. Differentiating that action [recovers the logarithmic derivative of the original matrix](ZilberPink/ScottLogActs.lean) because the Lie algebra has zero center. Scott's circuit argument and the nondegenerate Killing form show that the moving cocycle is a coboundary. Hence each derivation kills the [trace of every original return](ZilberPink/ScottLogTrace.lean). The result applies to ordinary complex analytic continuation and makes no comparison to a profinite path under the same automorphism.

## Independence of normalized moving traces

The ordinary complex monodromy of the conjugated equation is computed on the conjugate punctured plane. The permitted slides transport the labeled punctures and based loops. No field automorphism is applied to a complex limit or to the points of a path.

* [MotionRealizationCompare](ZilberPink/MotionRealizationCompare.lean) proves that a Betti intertwiner between two variations of the same rank gives a conjugated intertwiner for the two return representations, for the same field automorphism and the same change of plane. The mark must be transported by that automorphism. The proof recovers a horizontal comparison, uses logarithmic behavior to prove it regular, and conjugates the resulting rational equation. For a fixed variation the entire representations agree. For equal ordinary Betti characters every moving trace agrees. This transports a nonintegral value without changing the conjugate or the slide.
* [MotionRealizationValues](ZilberPink/MotionRealizationValues.lean) and [MotionRealizationBounded](ZilberPink/MotionRealizationBounded.lean) therefore permit testing one normalized system. With $r$ the rank and $m$ the number of finite punctures, its splitting indices have absolute value at most $r(3m+2)$. After multiplication by the monic puncture polynomial the entries are polynomials of degree at most $m+2r(3m+2)$. Their coefficients need not be algebraic. Each reading records the set of all allowed moving traces and the central Betti trace. Deligne finiteness gives finitely many complete functions of marks and loops at fixed rank and puncture set in [MotionRealizationFinite](ZilberPink/MotionRealizationFinite.lean).
* [MotionSitesHomotopy](ZilberPink/MotionSitesHomotopy.lean) through [MotionSitesOmissions](ZilberPink/MotionSitesOmissions.lean) allow changing the ordinary mark by a slide fixing every puncture. Equality of readings holds simultaneously on all loops under the corresponding identification of fundamental groups. The slide on each conjugate plane may depend on the automorphism. [MotionSitesSplit](ZilberPink/MotionSitesSplit.lean) proves the moving Betti character independent of the splitting and its reference point.
* [MotionSitesAdjoints](ZilberPink/MotionSitesAdjoints.lean) and [MotionSitesTests](ZilberPink/MotionSitesTests.lean) replace the choices in `ExceptionalTraceTest` by one nonnegative integer mark at most $m$ and a finite list per rank for each remaining configuration. The listed systems have weight zero, full monodromy Lie algebra and the same character as their own moving adjoint. The bracket identifies the moving system with its iterated moving adjoint on loops. The resulting `BoundedDegreeTraceTest` is equivalent to the original exceptional trace test. On each line that passes `OmissionTest`, every variation has a moving loop realization. For the listed systems the test asks for finitely many loops detecting the rank-$r$ character. At each loop **every** neighborhood of the Betti trace must contain uncountably many numbers outside the moving trace set. This remains an arithmetic hypothesis. Neither finiteness of the lists nor the degree bound gives countability of the sets of traces, a bound on the ranks or a bound on coefficient heights.

## Physical rigidity and isolated data

In [PunctureRigidityCharacters](ZilberPink/PunctureRigidityCharacters.lean) physical rigidity means that every complex representation of the same rank with the specified local conjugacy classes on a meridian circuit is simultaneously similar to the original representation. The scalar Scott index criterion with irreducibility implies it. A weaker sufficient condition is countability of the possible traces among **all** representations with these peripheral classes, tested on words of length at most $2r^2$ in any finite monoid generating alphabet. The finite character test propagates countability to every word, and invariance under field automorphisms forces each such trace to be algebraic. Actual moved returns have the required peripheral classes.

At an algebraic ordinary mark, this gives simultaneous alignment and persistence under nearby specializations. For isolated data with a normalized split, the prescribed denominator and a polarized realization in the specified initial frame, every unmarked coordinate is algebraic. [PunctureRigidityDistinct](ZilberPink/PunctureRigidityDistinct.lean) and [PunctureRigidityAdjust](ZilberPink/PunctureRigidityAdjust.lean) allow repeated pole slots by selecting distinct sites, resizing the coefficient profile and keeping the central coefficient function and all original unmarked coordinates. The initial frame itself need not be algebraic. Physical rigidity of the moving system suffices for a moving loop realization of the original variation. No claim of unrestricted physical rigidity is used.

## Normalized punctures and extra deletions

Choose two distinct finite punctures $u,v$ and replace the coordinate $z$ by $(z-u)/(v-u)$. The normalized plane omits zero and one. This change may have transcendental coefficients.

* [MotionNormalizedIntegral](ZilberPink/MotionNormalizedIntegral.lean) and [MotionNormalizedSpectrum](ZilberPink/MotionNormalizedSpectrum.lean) identify disk omission for one variation, at any ordinary mark, with integrality of the unframed monodromy traces around every loop at every mark in every conjugate equation. It suffices to use a single realization with logarithmic ends and analytic conjugate equations. The proof changes to an algebraic ordinary mark to apply the spectrum theorem and then changes back. This criterion has no slide condition.
* [MotionNormalizedSites](ZilberPink/MotionNormalizedSites.lean) through [MotionNormalizedPullback](ZilberPink/MotionNormalizedPullback.lean) transport this criterion in both directions. Under $z=at+b$, the coefficient becomes $a A(at+b)$. The finite pole polynomial transforms with the factor $a^{|P|}$, preserving the numerator degree profile. In a conjugate equation the coordinate change uses $\sigma(a),\sigma(b)$. Ordinary continuation along the transformed paths is proved by the chain rule.
* [MotionNormalizedUniversal](ZilberPink/MotionNormalizedUniversal.lean) identifies the per-line test `ScottMotion.OmissionTest` with omission for every polarized variation, using the comparison with the moving adjoint. Consequently the test is invariant under any complex affine change. In [MotionNormalizedArithmetic](ZilberPink/MotionNormalizedArithmetic.lean), it holds unconditionally with at most one finite puncture. With two it is **equivalent to** `Fuchsian.ThreePointConnections`. This last arithmetic statement remains open. Full arithmetic **matching** on a line with at most two punctures already holds unconditionally, since the normalized base is arithmetic.
* [MotionRestrictionLoops](ZilberPink/MotionRestrictionLoops.lean) and [MotionRestrictionEquation](ZilberPink/MotionRestrictionEquation.lean) prove that adding finitely many deleted ordinary points preserves omission in both directions for a given variation and its restriction. Loops on the smaller open surject onto the original fundamental group. The extra points are regular for the coefficient equation. For the universal test, `OmissionTest.restrict` gives the implication from a larger deleted set to a smaller one. An arbitrary variation defined only on the smaller open need not extend.

## Exceptional configurations

[MotionNormalizedTest](ZilberPink/MotionNormalizedTest.lean) imposes the exceptional predicates only after changing coordinates. If full matching fails, every ordered pair of distinct finite punctures yields a normalized set of at least three points that is exceptional on every arithmetic envelope and contains a transcendental number. If its transcendence degree is at most one, the normalized set belongs to the isolated configurations. No invariance of exceptionality or isolation under complex affine changes is assumed. It therefore suffices for the analytic-to-rational equivalence to test only normalized configurations meeting these conditions in **every** ordered normalization. The rational point test and this omission premise remain to be proved.

[MotionRestrictionExceptional](ZilberPink/MotionRestrictionExceptional.lean) shows that `ExceptionalTraceTest` is equivalent to testing normalized exceptional sets of transcendence degree **at least two**. Indeed, if any exceptional configuration exists, every finite set is contained in a larger exceptional set containing zero, one and two algebraically independent numbers. The omission test on such sets would descend to every finite set. The argument uses upward closure of exceptionality under adding punctures and downward closure of the universal omission test.
