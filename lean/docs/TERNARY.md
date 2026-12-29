# Rational three-dimensional monodromy ideals

**Proved in Lean.** On an arithmetic base of period dimension at most one, only finitely many atypical subvarieties fail to be defined over the algebraic numbers. The result allows arbitrary fixed parts. It assumes the monodromy condition below and a proper period map for the actual period image. Finiteness of the remaining, arithmetic subvarieties is **open here**. The [general conjecture](../THEOREM.md) is open here too.

In arbitrary dimension Lean proves [realization of the moving adjoint](REALIZATION.md#realization-on-a-closed-fiber). The [arithmetic point criterion](#bases-of-any-period-dimension) is equivalent to the conjecture for this whole class on complex bases.

## Hypotheses

Let $V$ be a polarizable integral variation of pure Hodge structure on a [smooth irreducible complex coordinate model](../ZilberPink/SPModelObj.lean) $X$. Write $a(Y)$ for the generic Hodge orbit dimension on $Y$, $p(Y)$ for its period dimension and $a(x)=a(\{x\})$. We call the base [arithmetic](../ZilberPink/ArithmeticModel.lean) if its projective image is stable under every automorphism of $\mathbb C$ fixing $\overline{\mathbb Q}$. Equations over $\overline{\mathbb Q}$ for the embedded locally closed set suffice.

The [ternary ideal condition](../ZilberPink/SpinDimensionIdeals.lean) requires each simple complex ideal of the Lie algebra of connected algebraic monodromy to be three-dimensional and individually defined over $\mathbb Q$. Loops may permute the ideals. The ideal condition alone does not require a rational isotropic vector. [Examples](../ZilberPink/FilteredLie/Ternary.lean) include finite sums of one weight whose positive-period summands each have rank at most three or monodromy Lie dimension at most five. Regular pullbacks between smooth bases, external sums and same-weight sums [preserve the condition](../ZilberPink/TernaryDescent/Arithmetic.lean).

## Fields of definition in every dimension

| Hypotheses in addition to the ideal condition | What Lean proves |
| --- | --- |
| Any complex base | There is **one** finite set $S\subset\mathbb C$ such that every special subvariety is cut out in $X$ by finitely many homogeneous equations over a finite extension of $\mathbb Q(S)$. The extension can vary. |
| Any closed input $D\subseteq X$ | Enlarge $S$ once for $D$. The same conclusion holds for every subvariety optimal inside $D$ for either defect $a(Y)-\dim Y$ or $a(Y)-p(Y)$. |
| Arithmetic base and [monodromy orbit dimension equal to $a(X)$](../ZilberPink/BKUFiberBranchMoving.lean) | Every special subvariety for $V$ and for its external powers is defined over $\overline{\mathbb Q}$. This hypothesis on orbit dimension holds for the moving adjoint. |

For the first two rows combine `HasTernaryIdeals.common_field` and `CommonField.optima` with `CountableConjugates.equations` in [Fields](../ZilberPink/TernaryDescent/Fields.lean). For the last see `HasTernaryIdeals.arithmetic` and `power_arithmetic` in [Arithmetic](../ZilberPink/TernaryDescent/Arithmetic.lean). The parameters may be transcendental. These results give no uniform bound on extension degrees, heights or the number of special subvarieties. In the first two rows we prove no invariance of specialness under conjugation for $V$.

### How the fields are obtained

On a principal affine open $D(f)$, finitely many [normalized jets](../ZilberPink/Recenter/Transfer.lean) determine comparisons of the moving adjoint under automorphisms fixing finitely many parameters. A filtration comparison alone need not preserve rationality in an integral marking. The three-dimensional factors give [conic period lines](../ZilberPink/FilteredLie/Conics.lean). For a rational relation between two such lines, the [matching argument](../ZilberPink/FilteredLie/Matches.lean) gives an algebraic relation between parameters on analytic arcs. On that curve [infinitesimal monodromy](../ZilberPink/FilteredLie/Intertwiners.lean) forces the intertwiner to be rational up to scalar. The [assembled comparison](../ZilberPink/FilteredLie/Ternary.lean) preserves rationality of the point Lie space. It gives no rationality assertion for the whole comparison matrix.

[Conjugation](../ZilberPink/FilteredLie/Actions.lean) preserves group dimension, orbit and period ranks, and specialness for the moving adjoint on this open. To handle fixed parts on a general base, project a dense open by a finite covering onto $D(f)$. A finite list of auxiliary systems pairs the induced moving system with copies frozen at selected fibers. At each marked point **one** list member dominates the orbit increments for **all** nested pairs through that point. This gives countably many conjugates for each special meeting the open. Noetherian induction handles the complement. Normalized coefficients of defining equations with countably many conjugates are algebraic over the parameter field.

For absolute descent the [scalar incidence argument](../ZilberPink/TernaryDescent/Arithmetic.lean) uses a proper arithmetic envelope at each point of group-dimension drop. It propagates simultaneous scalar relations across the complement of a projection domain. This works for the moving adjoint. To pass to $V$ in the last row, the equality of orbit dimensions is essential to this proof.

## Which atypical members descend?

[`BKU.finite_nonarithmetic_period_one`](../ZilberPink/TernaryDescent/PeriodOne.lean) counts **all** atypical members that are not defined over $\overline{\mathbb Q}$, including nonmaximal ones. Assume an arithmetic base, the ternary ideal condition, $p(X)\le1$, and an admissible domain level containing monodromy with a proper period map. The analytic version uses reduced period closures without properness. Positive-dimensional subvarieties over $\overline{\mathbb Q}$ can contain infinitely many transcendental points.

On an arithmetic **curve**, [`BKU.finite_ternary_transcendental`](../ZilberPink/TernaryDescent/Frozen.lean) counts the nonalgebraic **points in the union**. The exceptions cannot always be discarded. Freezing the reciprocal Legendre system at a nonalgebraic point gives a [verified loss of two there](../ZilberPink/FilteredLie/Curves.lean) while preserving the ideal condition.

The proof has three steps.

1. Let $U$ on a curve have full monodromy orbit dimension. Pair $U$ with a copy frozen at $u$. If the orbit dimension drops by at least two at $x$ for this pair but by less than two for $U$, then $(x,u)$ is a special singleton on the external square or lies on a [correspondence dominant over both factors](CORRESPONDENCES.md) with loss at least two. Only finitely many such curves occur and their fibers have uniformly bounded size. For the moving adjoint on an arithmetic curve, special singletons on the square have algebraic coordinates. Thus the number of new losses with $x$ or $u$ nonalgebraic is bounded independently of $u$. Finitely many frozen fibers cover the additional losses due to the fixed part.
2. When $p(X)=1$, an arithmetic curve maps into $X$ and meets all but finitely many period values. Only finitely many exceptional values lack an algebraic representative. A special of constant period with an algebraic representative **modulo actual monodromy** descends by `MonodromySplit.special_descent_zero`. Freezing the moving system there forces the arithmetic envelope to have period dimension zero. Specialness makes the envelope equal to the given subvariety.
3. Each exceptional period fiber has finitely many irreducible components. For singularity alone, use the finitely many singular period values **at the supplied level**. This avoids assuming that a change of level or of field preserves singularities.

## Arithmetic invariance of the point projector

Let $P$ be a finite set of algebraic numbers and let $X=\mathbb A^1_{\mathbb C}\setminus P$. Choose an algebraic reference point $z$ and a monodromy splitting of a variation $V$ there. Assume every complex simple ideal of the moving monodromy Lie algebra has dimension three and is individually defined over $\mathbb Q$. The full monodromy may permute the ideals. Write $W$ for the **moving adjoint** of $V$.

The [finite trace theorem](../ZilberPink/TernaryRigidity/Orbits.lean) and [generic comparison](../ZilberPink/ArithmeticTransport/PrincipalLevel.lean) supply an integral arithmetic extension on the 2-adic lattice of $W$. The point comparison concerns a section of this extension. It applies even at critical points of all the period maps.

- [`marked_comparison`](../ZilberPink/TernaryComparison/MarkedPoints.lean) gives a number field of degree at most $C\deg(x)$ at every algebraic $x\in X$. Above its fixing subgroup, the local section normalizes the point Hodge Lie algebra of $W_x$ and fixes the vector of its orthogonal projector. Here $\deg(x)=[\mathbb Q(x):\mathbb Q]$.
- [`frozen_comparison`](../ZilberPink/TernaryComparison/MarkedPoints.lean) works for **all pairs** of algebraic marks $b,x$ with one extension. Take the compositum of their section fields. Its degree is at most $C^2\deg(b)\deg(x)$. For every absolute Galois element fixing that field, let $Z_b,Z_x$ be the corresponding matrices at the two marks. Write $F$ for `W.frozenPair b` and $P_{b,x}$ for `(F.gradingProjector x).val`. Then

$$
\operatorname{Ad}_{Z_b\oplus Z_x}\, P_{b,x}
= P_{b,x}\,\operatorname{Ad}_{Z_b\oplus Z_x}
\qquad\text{on }\operatorname{End}(W_b\oplus W_x).
$$

Both sections must lift the **same** Galois element. The frozen fiber carries its own arithmetic action. The theorem does not identify this paired action with the geometric monodromy of $F$. The fields work for every choice of connecting paths. The matrix identities hold under every [abstract embedding](../ZilberPink/ACGEmbedding.lean) $\mathbb Q_2\hookrightarrow\mathbb C$.

### Why the projector is invariant

1. A [rational similitude matching two highest Hodge lines](../ZilberPink/TernaryComparison/Germs.lean) yields a local algebraic correspondence. A power substitution allows both derivatives to vanish. [Resolving the marked branch](../ZilberPink/TernaryComparison/Branches.lean) retains the chosen germ even when its plane equation is singular.
2. [Continuation](../ZilberPink/TernaryComparison/Returns.lean) gives paired equations for ordinary loops and their Galois transforms. On each simple ideal the common centralizer of the powered returns consists of scalars. The determinants remove the scalar ambiguity after sixth powers. [Intertwining at level four](../ZilberPink/TernaryComparison/Sections.lean) then removes all positive powers, including the one used to fix the correspondence coefficients.
3. [Rational half-turns](../ZilberPink/TernaryComparison/Similitudes.lean) give fixation of rational Hodge vectors of type $(0,0)$. On a ternary summand with such a nonzero vector, the projection of the point Lie algebra in adjoint coordinates lies on that middle line. On the other summands every nonzero rational Hodge map to a ternary summand is a similitude. This gives equivariance **on the point Lie subspace of the source**.
4. Apply the test to [all four components of an auxiliary projector](../ZilberPink/TernaryComparison/LieAlgebras.lean) for the joint Lie algebra. This proves normalization. [Equivariance under the normalizer](../ZilberPink/BKUFieldPositiveNormalizer.lean) yields the displayed identity for the canonical projector on the full endomorphism space.

The field degree bounds the index of a subgroup of the absolute Galois group. The comparison gives no lower bound on the size of its matrix image and no bound on the integer needed to clear the projector. It does not characterize all Hodge tensors at a mark or compare projectors at conjugate marks.


For example, in ordinary linear algebra the projector onto $\mathbb Q(1,2n)$ for the usual dot product has entries in $\mathbb Z_2$ and least clearing integer $1+4n^2$. A trivial action fixes every one of these projectors. This illustrates why dyadic integrality and invariance alone cannot bound an integer denominator. It gives no counterexample for a fixed variation.

### Comparison with the point group

Assume the same ideal condition on the moving adjoint over the arithmetic punctured line. [Theorem `principal_marks`](../ZilberPink/TernaryComparison/HodgeSections.lean) chooses one extension and a comparison field $L_b$ for each algebraic mark $b$. For one constant $A$,

$$
[L_b:\mathbb Q]\le A[\mathbb Q(b):\mathbb Q],\qquad
[L_bL_c:\mathbb Q]\le A[\mathbb Q(b,c):\mathbb Q].
$$

Here $L_bL_c$ is the compositum. Over the ground and chart fields the two level-four kernels each have index at most $4^{r^2}$ for moving rank $r$. This gives the joint bound even when the two chart fields overlap. The following statements use these same fields for every path and embedding. On a pair, use the same Galois element fixing the compositum and the same embedding $\mathbb Q_2\hookrightarrow\mathbb C$ on both fibers. The two paths are arbitrary.

**Without a hypothesis on the forms**, these sections normalize every rational Lie subalgebra of the generic Lie algebra containing the marked circle grading. For a pair, the generic Lie algebra here is that of $W_b\oplus W$ with the first fiber held constant. The grading is taken at $c$. The [proof](../ZilberPink/TernaryComparison/Intermediate.lean) pulls the subalgebra back through the adjoint representation. Its projector commutes with the inner derivations from that subspace. Between ternary summands, each rational Hodge map is zero, is a similitude, or singles out a rational middle line killed by every source derivation intertwining the map with a target derivation. In the last case the source vectors in question project onto that line. The section fixes those rational Hodge vectors.

Fix a path from the mark to the reference fiber. In positive moving rank, if short tensor tests give a filtered rank bound at the mark, [fourth_invariant](../ZilberPink/HodgeTensors/Members.lean) gives one fourth-order line with this rank bound that is stable under all the sections transported along that path. In rank zero the line is a padded scalar. It uses a projector **inside** the generic Lie algebra. Length for the original polarization is at most $CH^e$ for input cutoff $H\ge1$ under the integral polarization. The exponent depends only on rank. The constant can depend on the variation, including the frozen fiber, and the reference mark. This line may differ from the [quadratic construction](GLOBAL-COUNTS.md#counting-with-tensors-of-unrestricted-order).

**With compatible forms**, the sections belong to the point Mumford–Tate group itself. On a pair they belong to the joint group. They fix every integral type-$(0,0)$ tensor in every ordinary or padded tensor power. Compatibility asks for a decomposition into supported ternary blocks. Whenever the same nonzero complex scalar makes two block gradings rational, the block forms must be similar over $\mathbb Q$. For a pair, this includes comparisons across marks. Neat monodromy of $V$, or generation by unipotents for $W$, suffices on this punctured line.

Here is why this additional test works. A rational element of the Lie normalizer in the trace complement of the point Lie algebra commutes with the grading. Use the auxiliary group of isometries normalizing the point Lie algebra and commuting with the block projections and the maps obtained by inserting rational Hodge similitudes between blocks. For such a Lie element in the auxiliary Lie algebra, the restriction to each block is a scalar multiple of the grading. The scalars have rational squares, since the grading squared has trace eight. [Rational conjugacy](../ZilberPink/TernaryComparison/RationalRotations.lean) gives Hodge similitudes on the required pairs of blocks. Commutation with these maps forces proportional nonzero scalars over $\mathbb Q$ to be equal. Their sum vanishes by trace orthogonality. Separating the square classes by field automorphisms shows all scalars vanish. This gives [Lie containment](../ZilberPink/TernaryComparison/LieContainment.lean). A positive power of the section then belongs to the point group. Congruence to the identity modulo four allows one to remove the power by testing rational tensor lines.

**Still open** are the converse from Galois stability to Hodge type, comparison of all Hodge tensors across conjugate marks, and the growth bound for the shortest separating witness. These results concern the constructed dyadic sections of the moving adjoint. They supply neither a general étale realization of $V$ nor the hypotheses of the manuscript.

## The remaining estimates

**All three universal tests below are open in Lean.** Each is equivalent to the indicated finiteness assertion. The tests have different domains. A [full ternary system](../ZilberPink/SpinProductFull.lean) satisfies the ideal condition and its monodromy and generic Hodge group have equal Lie spaces.

### Arithmetic bases of period dimension at most one

Test only $D=\mathbb P^1\setminus\{0,1,\infty\}$. For each weight-zero full ternary system $U$ on $D$ and **each** algebraic $c\in D$, let $W$ be $U$ together with the constant fiber $U_c$. Find $A,k\in\mathbb N$ depending on $U,c$ such that for every algebraic $x\in D$ with $a_W(D)-a_W(x)\ge2$,

$$
\operatorname{lossCost}_W(x)\le A[\mathbb Q(x):\mathbb Q]^k.
$$

[`lossCost`](../ZilberPink/PointBounds/Curves.lean) is the least denominator of any [rational projector certificate](../ZilberPink/GradingProjectorCert.lean) of a loss of at least two. The subspace must be Lie-closed, contain the circle grading and have filtered rank at most $a_W(D)-2$. The full point Lie algebra gives one candidate.

[`threePointBound_iff_period_one`](../ZilberPink/TernaryDescent/ThreePoints.lean) proves equivalence with finiteness of optima for $a(Y)-\dim Y$ on every closed input for **all** arithmetic bases of period dimension at most one with the ideal condition. The input can be complex and the variation can have any pure weight and fixed part. In the same file `threePointBound_iff_proper` proves equivalence with the proper-map conclusion on this class at **all** admissible domain levels containing monodromy. That conclusion gives finitely many maximal members and a closed, proper union. Its converse uses a closed period embedding in the tested dimension. Finite coverings in the reduction can introduce monodromy permuting the ideals. The [neat punctured-line theorem](RATIONAL-CURVES.md#variations-of-arbitrary-rank) leaves this test open.

**An equivalent test with the invariant projector.** Choose one reference point on $D$, for instance $2$. In [`MovingProjectorBound`](../ZilberPink/TernaryComparison/Denominators.lean), take $U$ to be the moving adjoint of an arbitrary variation split there and satisfying the ideal condition. At the same marks $c,x$ and with the same loss of at least two, ask for a nonzero integer $d$ such that

$$
d P_{c,x} \text{ has integral entries},\qquad
|d|\le A[\mathbb Q(x):\mathbb Q]^k.
$$

Here $P_{c,x}$ is exactly the [invariant projector above](#arithmetic-invariance-of-the-point-projector). The constants may depend on the system and $c$. `threePointBound_iff_moving` proves equivalence for any one chosen reference point. In one direction the full projector supplies a certificate, and the frozen joint ranks agree on passing from a full system to its moving adjoint. In the reverse direction finiteness of high-loss points gives a constant bound. This does not identify the minimum `lossCost` with the denominator of the full projector. **The bound remains open without further hypotheses.** See the [isotropic case](#a-proved-case-on-the-three-punctured-sphere) and the [local monodromy criteria](#finiteness-from-meridian-powers).

For the counting step, a [separate conjugation theorem](../ZilberPink/TernaryDescent/ThreePoints.lean) supplies one number field on the square. Adjoin $c$. Conjugation over this field preserves the joint point orbit dimension. The [count](../ZilberPink/BoundaryCount/Conclusion.lean) at denominator cutoff $H$ is $O(H^\eta)$ for every $\eta>0$. The proposed bound would apply at every conjugate. Taking $k\eta<1$ bounds the degree and hence the denominator. The count then gives finiteness. [On an individual complex curve](../ZilberPink/FilteredLie/Curves.lean), it suffices to find $\delta,\epsilon>0$ such that at least $\delta d^\epsilon$ distinct conjugates have lifts of loss at least two with certificates bounded polynomially in $d$. Here $d$ is the degree of the normalized coordinate tuple over the parameter field. See the [relative counting argument](../ZilberPink/FilteredLie/Counting.lean).

### A proved case on the three-punctured sphere

[`BKU.thrice_isotropic`](../ZilberPink/TernaryDescent/Isotropic.lean) gives the full proper-map conclusion on $D$, and more generally on any smooth model receiving a regular surjection from $D$, under two further conditions.

- [Every loop preserves each ideal](../ZilberPink/TernaryHeight/Envelopes.lean) in the moving adjoint.
- For each ideal the restricted polarization has a [nonzero rational null vector](../ZilberPink/MatchSpinIdeal.lean).

There is no requirement of neatness, an initial split integral lattice, a particular pure weight or a bound on the number of ideals. For each frozen fiber, `threePointBound_isotropic` proves the estimate with **exponent zero**. Both $c$ and $x$ can be arbitrary complex points. The finite bound depends on the system and on $c$. The proof gives no algorithm to compute it. Separately, `thrice_isotropic_list` gives finite optima for a weight-zero sum of any length when each positive-period summand has rank three with rationally isotropic polarization.

The proof uses the following surjection onto $D$ from another genus-zero base.

$$
t=\tfrac14(u+u^{-1})^2,\qquad
u\in\mathbb P^1\setminus\{0,\infty,1,-1,i,-i\}.
$$

Near each deleted point one of $t$, $t-1$ and $1/t$ is a square of a local function. Each peripheral loop upstairs maps to a square. Consequently the pulled-back monodromy lies in the subgroup **generated by** squares of monodromy elements downstairs. For a ternary isometry in isotropic coordinates, correct the determinant and write the resulting rational matrix as $\operatorname{Sym}^2 B$ with $\det B=1$ over $\mathbb C$. The [retrieval identity](../ZilberPink/SpinLiftTrace.lean) shows that $(\operatorname{tr}B)B$ is rational. Hence $B^2=(\operatorname{tr}B)B-I$ is rational even when the trace vanishes. Thus each determinant-corrected monodromy element upstairs has a rational spin lift. We need no choice of lifts compatible with multiplication. An invariant integral lattice for each subsystem lets us invoke [finiteness with an elliptic comparison on punctured lines](RATIONAL-CURVES.md). Surjectivity gives finiteness downstairs.

This proof does not cover arbitrary permutations of the ideals or anisotropic forms. Direct images from other curves can introduce permutations. We therefore cannot deduce the universal arithmetic period-one assertion from this proved case.

### Finiteness from meridian powers

Let $X=\mathbb A^1_{\mathbb C}\setminus T$ with $T$ any finite set. Assume the rational ternary ideal condition above for $V$. At each tested finite puncture $p$, choose one meridian based at a common mark, and write $M_p$ for its action on $V$. A test with exponent $n$ asks that $\lambda_p M_p^n-I$ be nilpotent for some nonzero complex scalar $\lambda_p$.

[The local criterion](../ZilberPink/TernaryComparison/UnipotentCovers.lean) allows either of the following.

1. Use exponent one at all finite punctures except possibly one, where there is no test.
2. Use exponent two at two distinct finite punctures and exponent one at all the others.

**No test at infinity is required.** For $T=\{0,1\}$ it suffices that *one* of the two finite meridians be projectively unipotent, or that *both squares* be projectively unipotent.

Under either condition relative optima in every closed input are finite. At a domain level containing monodromy with proper period map, `BKU.ternary_meridian_powers` gives finitely many maximal atypical members and a closed proper union, including the singularity test on the period image. No neatness, individual invariance of the ideals or input null vectors are required. For neat levels see the [earlier theorem](RATIONAL-CURVES.md#variations-of-arbitrary-rank).

For every complex mark $b$, `SpinProduct.frozen_projectors_of_meridians` bounds the denominator of the joint point Lie projector at **all complex** $x$ with a loss of at least two orbit dimensions. It applies separately to the original variation with a frozen fiber and to the moving adjoint with a frozen fiber. Each bound is constant in $x$, may depend on $b$ and the system and is ineffective. It follows from finiteness of the high-loss set. This proof is independent of the arithmetic invariance theorem.

The more general result `BKU.ternary_of_unipotent_pullback` requires a regular surjection from a punctured line onto the smooth base such that the moving adjoint has unipotent generators after pullback. To produce one in case 1, the adjoint action cancels the scalar, and a cyclic substitution $v\mapsto b+v^N$ uses quasi-unipotence at the exceptional puncture $b$. In case 2, first substitute

$$
u\longmapsto b+(c-b)(u+u^{-1})^2/4,
$$

where $b,c$ are the two punctures tested at exponent two. Delete the poles and the preimages of $T$. The local exponent is two above $b,c$ and one above the other finite punctures. Only the pole at zero needs a further cyclic substitution. [The meridian calculation](../ZilberPink/TernaryComparison/Meridians.lean) tracks powers up to conjugation, and the finite meridians generate. Both substitutions have a punctured line as source. A general finite cover need not have genus zero.

Upstairs, unipotent generators allow splitting into ternary subsystems and a part of period dimension zero. Apply [punctured-line finiteness](RATIONAL-CURVES.md) there. Surjectivity transfers finiteness for each frozen sample of the moving adjoint. [The fixed part](../ZilberPink/TernaryComparison/UnipotentCovers.lean) can be grouped with a frozen fiber to recover the assertion for the original variation. Quasi-unipotence alone at every puncture gives no proof of either local condition.

### Bases of any period dimension

[**`ternaryConjecture_iff_frozenTernaryTest`**](../ZilberPink/TernaryComparison/Target.lean) proves equivalence of the following arithmetic and complex tests. The key is that the targets of the arithmetic matching construction can themselves be taken with rational three-dimensional ideals. Fullness means equality of the generic Hodge and connected monodromy Lie algebras.

- **Arithmetic bases.** On each $D(f)\subseteq\mathbb C^d$ with algebraic coefficients, test each full ternary weight-zero system with a copy frozen at **each** algebraic parameter separately. Require that algebraic points of orbit loss greater than $d$ are not Zariski dense. This test is [equivalent to the proper-map assertion](../ZilberPink/TernaryDescent/Tests.lean) quantified over **all admissible domain levels** containing monodromy. A converse from neat levels on arithmetic bases alone remains open.
- **Complex bases.** [`ternaryConjecture_iff_field_bound`](../ZilberPink/TernaryDescent/Tests.lean) uses the connected neat levels of the [sheaf conjecture](../ZilberPink/BKUStatement.lean), restricted by the ideal condition. Test full ternary weight-zero systems on complex principal opens. For each positive-dimensional irreducible closed input $Y$ with $p(Y)=\dim Y$ and each finitely generated field $K\subset\mathbb C$, bound the denominator of the **full point Lie projector** at every [isolated excessive loss](../ZilberPink/RelativeMaximalPoints.lean) in $Y$ with coordinates algebraic over $K$. A separate bound is allowed per system, input and field.

### Equivalent estimates at algebraic points

In the arithmetic test fix $B=D(f)$, a full ternary variation $V$ of weight zero and an algebraic mark $c$. Put $J=V\oplus V_c$ with $V_c$ constant. [Lean](../ZilberPink/TernaryComparison/PointTests.lean) gives two other tests, each equivalent to the conjecture for the class when required for all these data. **Both are open.**

1. **Uniform bound.** At every algebraic $x$ with $a_J(x)<a_J(B)-\dim B$, exhibit a rational Lie subalgebra in the endomorphism space containing the Hodge grading after complexification. Require filtered rank strictly below $a_J(B)$ and an orthogonal projector cleared by a nonzero integer of absolute value at most $N$. One $N$ works for this $B,V,c$. No optimality test is needed.
2. **Polynomial bound.** For each source-optimal $Z$ in $B$ and every algebraic point $x\in Z$, take a polarized frame of the same weight, labels and form as $J_x$. Its Mumford–Tate group must contain the point group and have **Lie dimension** at most the generic group dimension on $Z$. Require that the denominator of its full Lie projector be at most $A(1+m)^k$, where $m$ is the absolute joint degree of the coordinates of $x$ in some nonzero chart. The frame may be auxiliary. For an optimal singleton the dimension cap forces equality of the groups. The constants are independent of $x,Z$ and may depend on $B,V,c$.

The polynomial test measures only algebraic points, yet its dimension cap uses optima of **every** dimension. One can use intrinsic height in place of the denominator. An equivalent version uses $V$ alone on each irreducible closed input defined over $\overline{\mathbb Q}$, with constants allowed to depend on that input.

**Why algebraic samples suffice.** The [sampling argument](../ZilberPink/ModelConjugation/PointDegree.lean) fixes a degree budget for a sample in $Z$ using $\deg Z$ times the size of its conjugacy orbit over fixed coefficients. It therefore fixes a tensor height cutoff before selecting the sample. Failure of bounded tensor persistence is confined to a single proper closed subset of $Z$. A linear section with integer coefficients avoids it and gives an algebraic point within budget. This step needs no Hodge-generic algebraic point. The point certificate then bounds the intrinsic height of $Z$, to which the orbit count applies.

The [version for subvarieties](../ZilberPink/TernaryComparison/ArithmeticTests.lean) bounds intrinsic height or full Lie denominator of each optimum $Z$ by $A(1+\deg Z\,[\mathbb Q(v):\mathbb Q])^k$ for any algebraic tuple $v$ supplying coefficients of equations for $Z$. See [absolute and relative degrees](../ZilberPink/ModelConjugation/AbsoluteDegree.lean).

## Prior work and scope

[Baldi, Klingler and Ullmo](https://arxiv.org/abs/2107.08838) formulate the target, including singularity of the period image. [Cattani, Deligne and Kaplan](https://arxiv.org/abs/alg-geom/9402009) prove algebraicity of Hodge loci. For fields of definition compare [Klingler, Otwinowska and Urbanik, Theorem 1.12](https://arxiv.org/pdf/2010.03359#page=5) on weakly non-factor specials, and [Urbanik](https://arxiv.org/abs/2106.09342) on differential equations and jets. For the comparison between analytic counts and numbers of conjugates see [Pila and Zannier](https://people.maths.ox.ac.uk/pila/PilaZannier.pdf).

These Lean results carry no priority claim. For modular curves see [Papas](https://arxiv.org/abs/2611.39180) on curves in $Y(1)^3$ using $G$-functions. For a broader Shimura setting see the [OpenAI preprint](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026). The [manuscript review](../../REVIEW.md) lists separate sources and open comparison problems. These Lean results leave the manuscript's general trace comparison, filtered descent and construction of a family with compatible Betti, de Rham and étale realizations unverified.
