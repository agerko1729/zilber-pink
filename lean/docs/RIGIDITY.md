# When does a filtered connection descend?

[An unconditional result for rank at most two](SPECTRA.md#rank-two-on-any-line-with-algebraic-punctures) gives a finite orbit of the entire dyadic character on any punctured line over the algebraic numbers, at every algebraic mark. It also applies to certain higher-rank systems.

On the affine complex line punctured at algebraic numbers, [descent of the unfiltered connection](../ZilberPink/HiggsScalarFiltered.lean) suffices for the moving Lie system of any monodromy splitting. One may even [test the original connection](../ZilberPink/ArithmeticRetractMoving.lean). This reduces an existence question in [the filtered descent tests](FRAMES.md#polynomial-equations-for-descent). It leaves descent of a general unfiltered connection open.

## Rigidity index and arithmetic descent of a connection

On a sphere with finitely many algebraic punctures including infinity, an integral polarized variation with irreducible complex monodromy and positive ordinary rigidity index has a logarithmic realization of its connection over the algebraic numbers. The basepoint may be transcendental. This is a sufficient arithmetic criterion from the ordinary loop matrices alone. In rank two, positive period and at most three punctures imply both hypotheses.

The index in `AffineLine.rigidityIndex` is twice the square of the rank minus the sum of the local centralizer codimensions in the full matrix algebra. The cost in `Fuchsian.Physical` is computed on the actual normalized splitting frame. Boundary evaluations give the normalized residue up to a change of basis and nonzero scalar, including the change of sign at infinity. Centralizers agree for the normalized logarithm and its exponential. Reading the logarithmic marking along a small circle gives the ordinary meridian in a changed basis, with reversed orientation at infinity. The resulting equality of costs holds even for complex punctures.

For two systems with the same splitting profile, the proof applies the differential comparison to global polynomial matrix sections. Lagrange interpolation cancels the finite boundary terms of the trace pairing against its term at infinity. A dimension inequality yields a nonzero horizontal map in at least one direction if the local similarity classes agree and the index is positive. The source has irreducible monodromy, so the kernel or image calculation makes this comparison invertible. No variation is required on the target system. The normalized spectra have rational eigenvalues. Thus coefficient conjugation preserves the local similarity classes, including their nilpotent block sizes, and the global arithmetic descent test applies.

For context, see [Katz, *Rigid Local Systems*, Theorem 1.1.2 and Corollary 1.1.3](https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf#page=19). The formal argument uses the centralizer expression directly. It does not prove the general equivalence of physical and cohomological rigidity.

The first filtered corollaries, `arithmetic_filtered_of_index` and `arithmetic_moving_of_index`, require a splitting adapted to the filtration with strictly separated degrees. The infinitesimal argument below removes that restriction. The index of an adjoint system may differ from the original index. The retract argument bypasses a second index test.

### Audit names

Under `ZilberPink.Fuchsian.Physical`

- `kernel_of_positive`, `comparison_of_similar`, `comparison_conjugate`
- `codim_log`, `codim_meridian`, `cost_eq_local`, `positive_iff_index`
- `arithmetic_of_index`, `arithmetic_rank_two`
- `arithmetic_filtered_of_index`, `arithmetic_moving_of_index`

## Infinitesimal rigidity on a punctured plane

Let a polarized variation be given on the affine line minus any finite set. Work in a local flat marking. A holomorphic section of filtration step p whose derivative still lies in step p defines a graded section killed by the Higgs field. A local maximum of its graded Hodge energy forces its projection to type p to be locally constant in the flat marking. The proof uses the first nonconstant term of a projected holomorphic lift and the polarization signs of the adjacent layers. Twisting by a nonvanishing holomorphic scalar gives a comparison principle for the logarithm of the energy wherever the energy is positive.

The global result takes an actual graded field with such lifts in the local markings. It requires the field energy to have subpower growth at each puncture and infinity. Precisely, multiplying any fixed natural power of the energy by the norm of the local boundary coordinate must give a continuous function vanishing at the end. Disk comparison forces constant energy, hence the field is flat and fixed by monodromy. For the endomorphism variation, a field of nonzero degree vanishes if the original system has full Lie monodromy or has irreducible complex monodromy.

In a global frame with connection matrix A, take a holomorphic matrix F whose covariant derivative F′−AF+FA lowers the filtration by at most one. At each end require that the local Betti endomorphism represented by F differ from a holomorphic endomorphism of the ramified logarithmic frame by a filtration-preserving endomorphism. The latter can be unbounded. The nilpotent exponential and Weil diagonal estimates bound the energies of all strictly negative components by powers of the logarithm. Under either monodromy condition, induction starting with the lowest Hodge degree proves that F preserves the filtration. This assertion concerns infinitesimal deformations and includes a local condition at every deleted point.

Audit names are `ZilberPink.Coordinates.HiggsGerm.Section.flat`, `Section.log_maximum`, `Field.transport`, `endVanishing_of_full`, `endVanishing_of_irreducible`, `TameAt.estimate`, and `ZilberPink.Fuchsian.Realization.preserves_of_infinitesimal`.

## Arithmetic filtration from the underlying connection

Let the base be the affine complex line minus a finite set of algebraic numbers. In `Fuchsian.ArithmeticConnection V` the given integral variation has a frame realization of its underlying connection with algebraic rational-function coefficients and logarithmic ends. The property imposes no arithmetic requirement on the filtration, the comparison with Betti coordinates, or any Lie bracket.

For the moving variation of any monodromy splitting, this unfiltered property is equivalent to an arithmetic presentation with coordinate filtration and arithmetic Lie bracket. For a general variation, arithmetic descent of the filtration from the underlying connection follows under `Coordinates.HiggsGerm.EndVanishing`, which holds for full monodromy Lie algebra or irreducible ordinary complex monodromy. These conclusions use a single global change of frame. They do not assert that the period matrices in Betti coordinates are algebraic.

In particular, irreducible complex monodromy and positive ordinary rigidity index suffice for arithmetic filtered realization. If these conditions hold for a moving variation they suffice for simultaneous bracket descent. No separation of splitting degrees is required. Rank two with positive period dimension and at most three punctures including infinity satisfies the filtered conclusion.

## The infinitesimal argument

The proof differentiates rational functions in their coefficients by derivations of ℂ over the field of algebraic numbers. At algebraic inputs the formal coefficient derivative agrees with the field derivative of the value. Density extends identities of holomorphic functions from these inputs. The proof never interchanges an abstract field operation with an analytic limit.

Use an arithmetic connection frame and a second frame adapted to the filtration. For their horizontal comparison G the coefficient derivative δG gives a holomorphic matrix (δG)G⁻¹. Its covariant derivative lowers the filtration by at most one. At each end, use the unipotent ramified frame and an algebraic disk parameter. A finite Laurent expansion replaces a meromorphic filtration-preserving gauge by a rational one up to a holomorphically invertible factor. A logarithmic equation with nonresonant residue differences then extends the derivative in the ramified frame modulo filtration-preserving matrices.

Infinitesimal rigidity now implies that (δG)G⁻¹ preserves the filtration. Subspaces stable under all such derivations are invariant under automorphisms fixing the algebraic numbers. The proof uses vectors of minimal support and the common-kernel characterization of algebraic numbers. This gives filtered horizontal comparisons with every arithmetic conjugate, first at algebraic parameters and then everywhere off the punctures. The existing orbit descent and bracket correction theorems produce the global arithmetic presentation.

The result leaves the existence of an arithmetic logarithmic connection for general integral systems open. It does not construct the arithmetic spread of an arbitrary variation over complex parameters.

### Declarations for inspection

```lean
#print axioms ZilberPink.ArithmeticDerivation.detects
#print axioms ZilberPink.ArithmeticDerivation.invariant_upper
#print axioms ZilberPink.ArithmeticDerivation.approximate_upper
#print axioms ZilberPink.ArithmeticDerivation.FieldComparison.tame
#print axioms ZilberPink.ArithmeticDerivation.ArithmeticComparison.vector
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.filtered
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_connection
#print axioms ZilberPink.Fuchsian.Physical.filtered_of_index
#print axioms ZilberPink.Fuchsian.Physical.moving_of_index
#print axioms ZilberPink.Fuchsian.Physical.filtered_rank_two
```

## Moving arithmetic presentation from the original system

An unfiltered arithmetic logarithmic realization of the original variation on an algebraic punctured line suffices for an arithmetic presentation of its moving Lie variation, with coordinate filtration and arithmetic bracket. No irreducibility, positive rigidity index, or hypothesis about arithmeticity of the original filtration is needed in this implication.

The intermediate result is descent of the underlying connection under flat complex retracts. The inclusion and projection give rectangular horizontal maps. Logarithmic growth at every end makes their entries regular on the punctured line. After scalar conjugation, all pairs of maps still factor through the same arithmetic connection. At one fixed point, invertibility of the product of a projection with a fixed inclusion is open as a condition on the projection. A countable subcover suffices to compare all conjugates, and invertibility at one point propagates throughout the line by the local differential equation. Orbit descent therefore gives an arithmetic connection on the retract.

For a subsystem the two flat polarizations provide an adjoint that retracts the inclusion. Passing to endomorphisms preserves arithmetic covariance and the logarithmic end condition. Apply the retract argument to the moving Lie subsystem and then use the filtration and bracket descent theorem.

One consequence applies when the original complex monodromy is irreducible with positive ordinary rigidity index, even if its moving subsystem is reducible. At an algebraic base point this criterion gives both the dyadic adjoint return property and an arithmetic filtered Lie presentation. The two conclusions use separate proofs. No comparison identifying the two realizations at an arithmetic period is asserted.

```lean
#print axioms ZilberPink.Fuchsian.Retract.of_regular
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.retract
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.presentation
#print axioms ZilberPink.Fuchsian.Physical.moving_of_original_index
#print axioms ZilberPink.Fuchsian.Physical.both_of_original_index
```

## Ordinary monodromy tests for an arithmetic connection

Fix any logarithmic realization of the given variation over an algebraic punctured line. Choose a finite family of ordinary loops generating the fundamental group as a monoid. For each automorphism of ℂ fixing the algebraic numbers, conjugate the coefficients of the differential system and solve the resulting system analytically along those loops.

The underlying system has an arithmetic logarithmic realization if and only if, for each conjugate separately, there is a complex frame at the base point making the return matrices for the generating loops algebraic. One does not need a common frame or a common number field across conjugates. The proof uses countability of finite arrays of algebraic numbers and the global horizontal comparison supplied by coincident marked returns.

There is also a one-conjugate criterion. Take an automorphism independent for the connection coefficients in the sense of `FilteredLine.IndependentAt`. Such an automorphism exists. Arithmetic descent is equivalent to the existence of one initial frame in which the conjugate generator matrices **equal** the original Betti generator matrices. Algebraicity of just one conjugate's matrices is not the stated test.

Applied to the moving Lie system, both criteria characterize joint arithmetic descent of its filtration, connection, and bracket. Applied to the original system, the all-conjugates condition suffices. These tests concern re-solving scalar-conjugate differential equations. No identity between their analytic continuation and scalar conjugation of the original analytic continuation is presumed or proved. The arithmetic monodromy tests remain to be established for general variations.

```lean
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_one
#print axioms ZilberPink.Fuchsian.ConjugateReturn.iff_algebraic
#print axioms ZilberPink.Fuchsian.ConjugateReturn.of_conjugate_realizations
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_algebraic
#print axioms ZilberPink.Fuchsian.ConjugateReturn.moving_iff_one
```

## Ordinary scalar monodromy after changing the coefficient embedding

Fix a pure variation of rank \(r\) on the affine line with finitely many algebraic punctures. Choose a logarithmic realization, an algebraic base point in the complement, and a finite set of loops generating its fundamental group as a monoid. The formal test takes one loop from each homotopy class represented by a word of length at most \(2r^2\). It first applies a field automorphism fixing all algebraic numbers to the **connection coefficients**, then solves the complex differential equation again along the chosen loop. It uses the trace of the actual return matrix. The resulting trace is independent of the initial frame.

An arithmetic unfiltered logarithmic realization exists precisely when one independent coefficient conjugate gives the same scalar traces as the original integral system on that list. Another necessary and sufficient condition asks, for each tested loop separately, that the traces over **all** coefficient conjugates fail to be dense in the complex plane. Countability, algebraicity, realness, or boundedness of these values on each loop are also each necessary and sufficient. If descent fails, on a single short loop the conjugate traces must form a dense, uncountable subset of the complex plane.

The proof transfers the commutant at an algebraic base point by conjugating regular horizontal endomorphisms. Jacobson density puts the new representation inside the complex span of the old one. Equal characters then give equal spans, semisimplicity and an intertwiner. There is no semisimplicity hypothesis on the conjugate. For the second criterion the return trace depends holomorphically on the numerator coefficients over the whole parameter space. Arithmetic conjugates are classically dense in their arithmetic envelope. If a scalar function on that envelope omits an open disk, its reciprocal after translation is bounded. Removable singularities on meromorphic disk tests give an algebraic scalar graph. Projection to the affine line then has finite image. A Baire argument also forces constancy directly from a countable set of orbit values.

Applied to the moving system this characterizes simultaneous descent of its filtered presentation and bracket. Applied to the original system it suffices for that descent. These results do not assert that the general conjugate system is a variation, or transfer an automorphism across analytic continuation. Neither the short ordinary trace condition nor finiteness of the separate dyadic trace orbit follows simply by applying a field automorphism to the original integral return matrices.

Audit names under `ZilberPink.Fuchsian.ConjugateReturn` include `conjugate_span_le`, `finite_shortLoops`, `iff_one_short`, `iff_countable_short`, `iff_algebraic_short`, `iff_real_short`, `iff_bounded_short`, `iff_nondense_short`, `exists_dense_trace`, `moving_iff_one_short`, `moving_iff_nondense_short`, and `moving_of_original_short`. Other standalone results are `ZilberPink.Coordinates.ProjectiveModel.finite_range_of_nondense`, `ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics.constant_of_countable_values`, and `ZilberPink.Arithmetic.matrix_match_of_trace`.

## Arithmeticity in rank two

Let the base be the complex line with a finite set of algebraic punctures removed. [Every integral polarized variation](../ZilberPink/ModularDescentRankTwo.lean) of rank two with positive period dimension admits a global filtered logarithmic realization over the algebraic numbers. This holds for arbitrary weight and without a rigidity index hypothesis. The realization uses a regular connection matrix in coordinates adapted to the filtration and has logarithmic ends in the sense of meromorphic changes of frame. The simultaneous filtered presentation with bracket also descends for any moving monodromy split. The result concerns existence of these presentations. It gives no arithmetic size bound or control of a Betti comparison matrix.

First consider an integral half-plane atlas. A nonconstant modular invariant has finite fibers on the line, hence extends meromorphically at the ends and is rational. Write it as $p/b$, with $b$ an algebraic power of the puncture polynomial, and put $q=p-1728b$. The local Legendre coordinate shows that away from algebraic inputs every root of $p$ has multiplicity at least three, every root of $q$ multiplicity at least two, and the roots are disjoint. For a field derivation over the rationals the coefficient derivatives of $p$ and $q$ coincide. If their common value $r$ is nonzero, root multiplicities give
$$4\deg p+3\deg q\le 6\deg r+\deg\gcd(p,q).$$
Both degrees on the right are at most the smaller of the two degrees on the left. Equality forces proportionality and contradicts nonconstancy. Hence all coefficients of $p$ are algebraic.

At an algebraic ordinary point a normalized Legendre solution has algebraic Taylor coefficients. This uses a nonsingular branch equation and the rational Legendre differential system. The same nonconstant projective solution works in suitable local bases of every arithmetic conjugate of the adapted connection. Analytic continuation of the vanishing cross product along a loop makes the two return matrices proportional. The horizontal polarization enforces absolute determinant one on both systems, so their traces have the same absolute value. The bounded trace theorem then gives an arithmetic connection. Positive period forces adjacent Hodge indices and irreducible monodromy in rank two. Re-marking after a Tate shift yields the upper-half-plane presentation, and irreducibility permits simultaneous filtration descent.

Key declarations in namespace `ZilberPink` include

- `ArithmeticDerivation.algebraic_of_ramification`
- `Legendre.ModularDescent.arithmetic_j`
- `Fuchsian.ProjectiveWitness.arithmetic`
- `Legendre.ModularDescent.arithmetic_upper`
- `Coordinates.Variation.elliptic_shift`
- `Fuchsian.arithmetic_rank_two_positive`
- `Fuchsian.filtered_rank_two_positive`
- `Fuchsian.moving_rank_two_positive`

## The original and moving connections

For an integral polarized variation on the affine line with finitely many algebraic points removed, the following are equivalent.

1. The original connection has an arithmetic logarithmic realization.
2. The moving variation of a monodromy splitting has an arithmetic logarithmic realization.
3. The moving variation has an arithmetic logarithmic presentation in a frame adapted to its filtration, with arithmetic bracket.

The equivalence holds for any choice of splitting and reference point. Consequently the short scalar trace tests of the original connection already characterize joint descent for its moving system. No arithmetic hypothesis on the comparison with Betti coordinates is imposed.

Fix an algebraic ordinary point and apply an automorphism fixing the algebraic numbers to the connection coefficients and the chosen initial frame. **Every new return belongs to the original complex algebraic monodromy group.** This follows from a rational line detector of that group. Integral Betti returns act by signs on its integral generator. Its tensor square is therefore fixed. Fixed tensors extend as horizontal sections. The logarithmic end estimates make these sections rational in the parameter, so their equations and initial values transfer to the new system. The fixed square detects membership in the original group. This argument proves containment and does not identify the new loop returns individually or assert that they are integral.

For the reverse implication in the equivalence, the normalized returns act on the moving Lie algebra by the conjugated moving returns. This follows by transferring rectangular horizontal maps. An arithmetic moving presentation identifies these returns with the ordinary ones up to a bracket automorphism. Over each such adjoint conjugacy class the original algebraic monodromy has only finitely many trace values. Apply the scalar trace criterion. The forward implication uses the horizontal retract and infinitesimal filtration rigidity described above.

Finite monodromy in any rank now suffices for arithmeticity of the original connection. Together with the positive-period result this includes **every** system of rank at most two. Direct sums of equal weight, endomorphisms and the specified polynomial tensor constructions preserve arithmeticity. The conclusion about the original variation concerns its unfiltered connection. A constant filtration need not descend.

Key declarations in `ZilberPink.Fuchsian` include

- `TensorAction.preserves`
- `ConjugateReturn.return_mem_monodromy`
- `ConjugateReturn.loop_acts`
- `ConjugateReturn.comparison_bracket`
- `FilteredLine.arithmetic_iff_original`
- `ArithmeticConnection.iff_moving`
- `ArithmeticConnection.of_finite_monodromy`
- `ArithmeticConnection.of_rank_le_two`
- `ArithmeticConnection.tensorAction`
- `ArithmeticConnection.sum`

## Systems generated by monodromy coefficients

Fix an algebraic base point. Suppose a family of systems has arithmetic connections. The weights and ranks may vary. For a new system it suffices that the trace of ordinary complex monodromy on a finite-index subgroup belongs to the unital complex algebra generated by the matrix and inverse-matrix coefficients of the family on that subgroup. No compatibility of filtrations is required. A tensor subquotient on a finite-index subgroup gives one such identity.

One fixed power of each loop lies in the subgroup. A finite block sum of the given equations suffices to express the resulting power trace. The block sum needs no common Hodge weight. Append the new integral system and apply the same tensor detector proof to this simultaneous representation. The identity is a regular equation on invertible matrices and holds on the algebraic closure of the joint returns. Arithmeticity of the input equations puts the new power traces, viewed as functions of loops for all coefficient embeddings, in one finite-dimensional space. The common annihilator argument gives finitely many scalar traces for every loop without assuming semisimplicity of conjugated returns.

When both the dyadic adjoint and the arithmetic filtered moving presentation exist for each input, the same character test also gives both conclusions for the new moving system. The dyadic implication uses the separate argument on profinite loops. Unconditional instances include virtual tensor subquotients of irreducible positive-index systems, and of rank-two systems on the thrice-punctured sphere.

Audit names in `ZilberPink.Fuchsian` include `IntegralSystem.mem_closure`, `IntegralSystem.power_fg`, `ArithmeticConnection.of_joint_power`, `ArithmeticConnection.of_joint_restriction`, `ArithmeticConnection.of_virtual_tensor`, `FilteredLine.both_of_joint_restriction`, `FilteredLine.both_of_virtual_index`, and `FilteredLine.both_of_virtual_rank_two`.

## A single curve for arithmetic connection tests

`ZilberPink.Fuchsian.threePointConnections_iff` compares two universal assertions. On the line with 0 and 1 deleted, ask that the underlying connection of every weight-zero integral variation have an arithmetic realization with logarithmic ends. This is equivalent to the existence of simultaneous arithmetic presentations of the moving connection, filtration and bracket for every integral variation of any rank and weight on every line with finitely many algebraic points deleted. `ThreePointConnections.arithmetic` also gives arithmeticity of the original, unfiltered connection on each such line. By `exists_threePointConnection_tests` there is a finite list in each rank on the three-point sphere that suffices. Its systems have weight zero, full monodromy Lie algebra, rank at least three and period dimension one. These lists are non-effective, and the rank is unbounded.

`ArithmeticConnection.iff_polynomial_pull` compares the two underlying connections across a regular map between arithmetic punctured lines given by a nonconstant polynomial with algebraic coefficients. Isolated ramification preserves the local logarithmic estimate by boundedness of the logarithmic derivative multiplied by distance to the puncture. Reversing the polynomial treats infinity. For the converse, dominance gives finite index of the image of the loop group. After taking a fixed positive power of every loop, the ordinary traces for all coefficient conjugates agree. The trace test then yields descent. This gives `ArithmeticConnection.iff_restrict` for deletion of additional algebraic points. The proof of `ArithmeticConnection.of_push` uses the marked sheet embedding in the pullback of the direct image along a polynomial cover. The punctured-line Belyi construction supplies the required cover after adding finitely many punctures.

The arithmetic test on the three-point sphere remains open in general. This result concerns arithmeticity of differential and Hodge data, separately from finiteness of optima. It covers algebraically punctured lines and does not establish the realization assertion for complex parameter families.

## Local returns and restrictions on the test systems

The cohomological dimension argument is due to [Leonard Scott, *Matrices and Cohomology*](https://doi.org/10.2307/1970920). For the classical two-generator trace calculus of Fricke and Vogt see [William Goldman, *Trace Coordinates on Fricke Spaces of Some Simple Hyperbolic Surfaces*](https://arxiv.org/abs/0901.1404). The calculations below are proved within the library.

### Ordinary meridians and rank three

On an algebraically punctured line, at an ordinary algebraic base point, conjugating the coefficients and initial frame of a logarithmic realization by an automorphism fixing the algebraic numbers preserves every continuous complex-valued similarity invariant of an ordinary peripheral return. The proof in `MeridianLimit*` shrinks the loop, rescales the equation on a circular annulus, and uses continuous dependence on the coefficients at the limiting residue system. The coordinate at infinity reverses the orientation. In a normalized splitting the residue has rational eigenvalues, so conjugation preserves its similarity class. This proof applies to traces and determinants, including traces of powers. The continuity argument alone does not recover the Jordan blocks of the return.

For every integral polarized variation of rank three on the thrice-punctured sphere, the underlying connection admits a logarithmic presentation over the algebraic numbers. The moving system admits simultaneous arithmetic connection, filtration and bracket data. No physical rigidity, absolute irreducibility or connectedness of algebraic monodromy is required. All ordinary coefficient-conjugated returns preserve the symmetric polarization in the original marking by containment in algebraic monodromy. The `FrickeSpin*` modules put this form in orthonormal coordinates and write each orthogonal generator as a signed rotation by a unit complex quaternion. Traces of the two generators and their product are algebraic by the meridian comparison. A four-term quaternion recursion gives algebraic traces on all words, so the ordinary short-word arithmeticity criterion applies. This uses the special three-puncture presentation and does not settle arbitrary rank three on other punctured lines. The stronger reductions below concern the rank of the moving system.

The principal declarations below are in `ZilberPink.Fuchsian`.

- `MeridianLimit.conjugateRep_eq` and `MeridianLimit.Invariant.conjugate`
- `FrickeSpin.lift_of_orthogonal` and `FrickeSpin.algebraic_words`
- `ArithmeticConnection.three_point_rank_three` and `FilteredLine.three_point_le_three`
- `exists_threePointConnection_tests_higher`

### Similarity of ordinary meridian returns

Let the punctures and basepoint on the affine line be algebraic. Let $A$ be a logarithmic realization of an integral polarized variation, and let $\sigma$ be any complex field automorphism fixing every algebraic number. For each ordinary based meridian, including the one at infinity, [the normalized return for the coefficient-conjugate connection is similar over $\mathbb C$ to the original Betti return](../ZilberPink/RegularSingularConjugate.lean). Thus every Jordan block is preserved. The intertwiner may depend on the meridian. This statement alone gives no simultaneous comparison on a generating set.

Here is the local argument. In a split frame the equation is $tU'=B(t)U$ in a coordinate at the end. The eigenvalues of $B(0)$ are rational and belong to $[0,1)$. The [coefficient recurrence](../ZilberPink/RegularSingularRecursion.lean) for $tY'=B(t)Y-YB(0)$ has a unique solution starting at $Y(0)=1$, since no two eigenvalues differ by a positive integer. A [norm estimate](../ZilberPink/RegularSingularBound.lean) proves convergence, and [termwise differentiation](../ZilberPink/RegularSingularSeries.lean) gives an [invertible holomorphic gauge](../ZilberPink/RegularSingularGauge.lean) near zero. [Transport around a small circle](../ZilberPink/RegularSingularMeridian.lean) therefore identifies the local similarity class with that of the constant residue system. [Coefficient conjugation preserves the similarity classes of the normalized residues](../ZilberPink/PhysicalIndexConjugate.lean). [Comparison of realizations](../ZilberPink/MeridianLimitConjugate.lean) removes the split-frame restriction. No field automorphism is applied to a limit of analytic continuation.

### A rank test for arithmeticity using the moving Lie algebra

Let $V$ be an integral polarized variation on an affine line minus finitely many algebraic punctures. Choose a [moving system](../ZilberPink/MOSplit.lean) $D$ and write $s$ for its lattice rank, the dimension of the monodromy Lie algebra of $V$. Choose an algebraic ordinary basepoint and a [generating circuit of meridians](../ZilberPink/ScottGenerators.lean), one for each puncture and one for infinity. Write $T_i$ for the ordinary complex return matrices **of the moving system**. If
$$\sum_i \operatorname{rank}(T_i-1)\le 2s,$$
then [the original connection has an arithmetic logarithmic realization](../ZilberPink/GroupRigidityArithmetic.lean). By [the moving comparison](../ZilberPink/ConjugateMovingOriginal.lean), the moving system also has an arithmetic presentation of its connection, filtration and bracket. This test places no irreducibility condition on the monodromy representation. The rank hypothesis remains a restriction, including on the three-punctured sphere.

The proof uses [equality in Scott's dimension inequality](../ZilberPink/GroupRigidityCircuit.lean). With no fixed vectors or covectors, the upper bound forces every cocycle that is a coboundary at the individual meridians to be a coboundary on the whole group. For each coefficient-conjugate system, apply an arbitrary field derivation $\delta$ over the algebraic numbers to its normalized ordinary returns $T$. The [logarithmic derivative](../ZilberPink/GroupRigidityBracket.lean) $\delta(T)T^{-1}$ acts by derivations of the moving bracket, hence by inner derivations. [Local similarity](../ZilberPink/RegularSingularConjugate.lean) gives local matrix coboundaries. The [Killing pairing](../ZilberPink/GroupRigidityKilling.lean) projects them to coboundaries in the moving Lie algebra. [Horizontal invariants descend](../ZilberPink/GroupRigidityConjugate.lean) to the [original moving system](../ZilberPink/GroupRigidityFixed.lean), which has no fixed vectors. Scott's argument now [annihilates the trace derivative](../ZilberPink/GroupRigidityTrace.lean) on every word. This gives algebraicity of all the conjugate traces. [The countable trace criterion](../ZilberPink/ReturnTraceCountable.lean) gives arithmeticity. Field derivations are applied exclusively to matrix identities.

### Smaller systems sufficient for the connection test

The `FrickeCartan*` modules strengthen the rank reduction. For any variation on any smooth base the dimension of the algebraic monodromy Lie algebra is at most three, equal to six or at least eight. The proof uses the Cartan decomposition of a semisimple Lie algebra, counts opposite root pairs spanning the dual Cartan subalgebra and uses reducedness in Cartan rank one. On the thrice-punctured sphere, monodromy Lie dimension at most five therefore gives an arithmetic connection in any original lattice rank. The entire three-point connection test is equivalent to testing finite lists in ranks six and at least eight. Every list member is itself the actual moving adjoint of an integral polarized variation, has full monodromy Lie algebra, weight zero and period rank one. The rank restrictions concern the moving adjoint. They do not classify the original systems of ranks four and five.

- `ZilberPink.Coordinates.Variation.monodromy_dimensions`
- `ZilberPink.Fuchsian.ArithmeticConnection.three_point_small_monodromy`
- `ZilberPink.Fuchsian.exists_threePointConnection_moving_tests`

The `FrickeBlock*` modules give another unconditional case on the thrice-punctured sphere. It suffices to exhibit, at one ordinary algebraic point, a decomposition of the identity as a sum of projections to complex subspaces invariant under ordinary monodromy, each of dimension at most three. The three-dimensional blocks must be orthogonal in the chosen coordinates. The embedding and projection matrices may have arbitrary complex coefficients, and no Hodge or lattice decomposition is needed. The preservation equations extend to the algebraic monodromy group, so every conjugated return acts on these blocks. Each meridian has algebraic eigenvalues by the determinant test with spectral parameter, and the eigenvalues on a block are among those on the whole space. The two-generator trace recursions imply algebraic character values on each block and hence on the sum.

- `ZilberPink.Fuchsian.FrickeBlock.algebraic_spectrum`
- `ZilberPink.Fuchsian.ArithmeticConnection.three_point_blocks`

### Simple moving factors and remaining three-point tests

In `FrickeIdeal*`, ordinary arithmeticity on the thrice-punctured sphere follows if every simple ideal of the complex moving Lie algebra has dimension at most seven and is individually preserved by moving monodromy at an ordinary algebraic point. A simple algebra of dimension below eight actually has dimension at most three. Otherwise the dimension count forces four roots spanning a two-dimensional space. Each reflection then preserves both pairs of opposite roots and hence a proper root line, contradicting irreducibility. The simple ideals span the moving algebra and are orthogonal for its nondegenerate Killing form. Normalizing bases produces the small complex blocks of the previous criterion. This permits arbitrarily many factors with no requirement that they split over the rationals.

Connected complex algebraic monodromy suffices for preservation. A bracket automorphism either preserves a simple ideal or sends it to its Killing orthogonal. Both conditions are closed and on invertible matrices they exclude each other. Applying this to the adjoint image of the original group also proves arithmeticity whenever the original algebraic monodromy is connected and has Lie dimension at most seven. A prime vanishing ideal is sufficient.

At a fixed ordinary algebraic point the three-point connection problem is now equivalent to testing finite lists in each rank of actual full moving adjoints of weight zero and period rank one. In each remaining example the sum of the ranks of the peripheral returns minus identity strictly exceeds twice the adjoint rank for every meridian circuit. Furthermore there must be a simple ideal of dimension at least eight or a simple ideal moved by a monodromy element. In residual rank six the algebraic monodromy is disconnected. These restrictions do not prove that the residual lists are empty or arithmetic. The Belyi reduction may increase the rank.

The principal declarations below are in `ZilberPink.Fuchsian`.

- `FrickeIdeal.simple_dimension` and `InvariantSmallIdeals.description`
- `ArithmeticConnection.three_point_ideals` and `ArithmeticConnection.three_point_no_permutation`
- `FrickeIdeal.preserves_of_preconnected`, `ArithmeticConnection.three_point_connected_ideals` and `ArithmeticConnection.three_point_prime_small`
- `exists_threePointConnection_residual_tests` and `ThreePointResidualTest.disconnected`

### The same test on the original Lie algebra gives two arithmetic conclusions

For algebraic punctures and an algebraic basepoint on the affine line, let $\mathfrak h$ be the complex monodromy Lie algebra of $V$. For each ordinary meridian return $T_i$ in a generating circuit, form the linear map $X\mapsto T_iX-XT_i$ from $\mathfrak h$ to the full matrix space. The sum of its ranks is the sum of the codimensions of the local centralizers in $\mathfrak h$. If the sum is at most $2\dim\mathfrak h$, [both the connection of $V$ and its dyadic trace satisfy the arithmetic criteria](../ZilberPink/AdjointMeridianLie.lean). The trace of the completed original representation has finite orbit under the subgroup of the absolute Galois group of $\mathbb Q$ preserving the marked plane. Thus the moving system has [the unique bracket-preserving dyadic extension on a suitable open subgroup of finite index](../ZilberPink/ScottLine.lean). The proof gives no bound on the index. As a [sufficient test in a normalized split realization of the moving system](../ZilberPink/AdjointMeridianResidue.lean), sum the ranks of the finite residue numerators and the corrected leading matrix at infinity.

The [dyadic argument](../ZilberPink/AdjointMeridianDyadic.lean) is independent of the argument for ordinary coefficient conjugation. Galois substitution permutes the punctures, preserves quasi-unipotence and [does not increase the rank of the difference from the identity](../ZilberPink/AdjointMeridianRank.lean) at the corresponding meridian. After any field embedding of $\mathbb Q_2$ into $\mathbb C$, [the moving representation still has no fixed vector](../ZilberPink/AdjointMeridianSubstitution.lean). The [closed conditions in the source field](../ZilberPink/AdjointMeridianLimits.lean) used for these arguments require no continuity of the embedding. A power of each meridian is unipotent and admits a basis with rational matrix entries. [Averaging over the intervening powers](../ZilberPink/AdjointMeridianPowers.lean) gives local coboundaries at the meridians themselves. Scott's argument proves algebraicity of the substituted traces on ordinary words. [Finitely many short words determine the whole character](../ZilberPink/AdjointMeridianCountable.lean). The compact Galois group therefore has only countably many characters in this orbit. Baire's theorem gives an open set of constancy, translation propagates local constancy, and compactness gives finiteness.

On the plane minus $0,1$, [the ordinary block criterion](../ZilberPink/FrickeBlockArithmetic.lean) likewise gives [finite dyadic trace orbit](../ZilberPink/AdjointMeridianBlocks.lean). It uses complex blocks of sizes at most three, with an orthogonality condition in size three. Their coordinates need not be arithmetic. [Both conclusions](../ZilberPink/AdjointMeridianSmall.lean) hold for every variation of lattice rank at most three, every variation with monodromy Lie dimension at most five, and every variation satisfying [the invariant small ideal test](../ZilberPink/FrickeIdealArithmetic.lean). In the last test the individual simple ideals must be preserved by monodromy. The argument gives no conclusion for arbitrary larger or permuted simple ideals outside the rank test. Neither of the two arithmetic conclusions identifies periods with their arithmetic transports.

The [ordinary conjugate trace theorem](SPECTRA.md#ordinary-conjugate-spectra-for-permuted-three-dimensional-ideals) allows arbitrary permutations of rational simple ideals of dimension three. In particular a rank-six moving system on the three-punctured sphere can require the ordinary test below only if some monodromy element exchanges the factors **and** neither factor is defined over the rationals. This extra restriction has not been established here for the dyadic test.

## Two traces in moving rank six

On the affine line minus zero and one, take a generating pair $a,b$ around one and zero with $ab$ peripheral at infinity. Such pairs exist at every base point. Write $w=aba^{-1}b^{-1}$. Suppose the moving adjoint of an integral variation has rank six. Its complex simple ideals can be exchanged by monodromy. In this case the following two arithmetic questions each have a test on **just $w$ and $w^2$**.

* For the ordinary test, fix any realization of the moving adjoint with logarithmic ends and an algebraic base point. The original variation has an arithmetic connection if and only if, for every automorphism of $\mathbb C$ fixing the algebraic numbers, the two traces of the returns of the coefficient-conjugated connection are algebraic. This yields an arithmetic filtered presentation of the moving adjoint by the existing presentation theorem.
* For the dyadic test, at the algebraic reference point act on the completed loops by the Galois action constructed from finite covers. The moving adjoint admits the arithmetic extension specified in `AffineLine.HasAdjoint` if and only if each of the two substituted traces has finite range. Equivalently, after any fixed field embedding of $\mathbb Q_2$ in $\mathbb C$, both traces are algebraic in a neighborhood of the identity of the acting group. No continuity of this embedding is used.

The proof resolves the identity into orthogonal projections on two three-dimensional spaces for the Killing form. Each bracket automorphism preserves or exchanges them. Exchanging elements have trace zero. For preserving elements the traces on the two spaces are separately algebraic if the total trace and the total trace of the square are algebraic. If the action exchanges the spaces, cyclically rotate the triple $a,b,(ab)^{-1}$ until both generators exchange them. The commutator changes by conjugation. The preserving subgroup is then generated by $a^{-2},a(ab)a^{-1},ab$. On each space, quaternion lifts give a quartic equation recovering the two missing pair traces from the peripheral spectra and the commutator data. This makes the trace on every word algebraic. The dyadic proof uses compactness and a countability argument for characters to pass from a neighborhood of the identity to a finite orbit.

The ordinary and dyadic tests are separate. Their two values are required for families of substitutions, even though the words are fixed. The proof does not show that the tests always pass or identify the two substitution actions. They apply in particular to the rank-six entries of the finite lists of remaining tests. Ranks at least eight are outside this calculation.

## Isolated coefficients and deleted points

For an algebraic finite puncture set and one algebraic ordinary point, arithmeticity of the underlying connections of all polarizable integral variations of fixed weight and rank is equivalent to algebraicity of every numerator coefficient in a countable collection of isolated presentations. The same equivalence holds with every unmarked coordinate in place of the numerator coefficients. The ordinary-point marking may have transcendental entries. For `ThreePointConnections` one can fix the finite punctures at zero and one, the marking point at minus one, the weight at zero, and the number of extra parameters at zero, taking the union over ranks.

Each tested presentation has the prescribed pole denominator, satisfies `NormalSplit` and has an actual polarized realization with the given marking. Isolation means that among nearby integral systems satisfying all arithmetic polynomial relations of the unmarked tuple, the unmarked coordinates stay fixed. For the forward implication, a horizontal comparison with an arithmetic equation lets one specialize the coefficients and the gauge together. Changing the marking by the specialized gauge keeps the integral returns. The nearby unmarked arithmetic tuples must therefore coincide with the original one. For the reverse implication, isolated presentations on the same punctured line exist with the same return matrices on a finite list of generating loops. Those returns determine a horizontal isomorphism, which is regular by logarithmic control at the ends.

Allowing moving punctures, `AlgebraicIsolatedPoles` already implies `ThreePointConnections`. For the latter it suffices to test configurations with finite punctures zero, one and one further point. To see why, translate any unmarked coordinate by a sufficiently large integer and delete the resulting ordinary point. Multiply both numerator and denominator by the associated linear factor. Extra slots remember the original tuple. Specializations preserve these polynomial relations, and the new puncture stays outside the images of the fixed generating loops. Integral returns on the smaller domain thus imply integral returns on the original line, preserving isolation. The variation itself restricts to the smaller domain. Algebraicity of the added point would imply algebraicity of the original coordinate.

For arbitrary configurations, weights and auxiliary lists, `AlgebraicIsolatedPoles` is equivalent to algebraicity of every member of the countable set `RigidData.allEntries`. The added puncture can have trivial local monodromy. Isolation depends on the full arithmetic relations of the presentation and can use the extra slots. These results give no proof that the general countable sets consist of algebraic numbers.

For arbitrary complex poles, see [ordinary conjugated traces](MOTION.md). There the tests for a variation and its moving adjoint agree, and one compatible motion per conjugate suffices for simultaneous comparison on the whole ordinary fundamental group.
