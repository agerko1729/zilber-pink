# Rational three-dimensional monodromy ideals

**Proved in Lean.** On an arithmetic base of period dimension at most one, only finitely many atypical subvarieties fail to be defined over the algebraic numbers. The result allows arbitrary fixed parts. It assumes the monodromy condition below and a proper period map for the actual period image. Finiteness of the remaining, arithmetic subvarieties is **open here**. The [general conjecture](../THEOREM.md) is open here too.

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

## The remaining estimates

**All three universal tests below are open in Lean.** Each is equivalent to the indicated finiteness assertion. The tests have different domains. A [full ternary system](../ZilberPink/SpinProductFull.lean) satisfies the ideal condition and its monodromy and generic Hodge group have equal Lie spaces.

### Arithmetic bases of period dimension at most one

Test only $D=\mathbb P^1\setminus\{0,1,\infty\}$. For each weight-zero full ternary system $U$ on $D$ and **each** algebraic $c\in D$, let $W$ be $U$ together with the constant fiber $U_c$. Find $A,k\in\mathbb N$ depending on $U,c$ such that for every algebraic $x\in D$ with $a_W(D)-a_W(x)\ge2$,

$$
\operatorname{lossCost}_W(x)\le A[\mathbb Q(x):\mathbb Q]^k.
$$

[`lossCost`](../ZilberPink/PointBounds/Curves.lean) is the least denominator of any [rational projector certificate](../ZilberPink/GradingProjectorCert.lean) of a loss of at least two. The subspace must be Lie-closed, contain the circle grading and have filtered rank at most $a_W(D)-2$. The full point Lie algebra gives one candidate.

[`threePointBound_iff_period_one`](../ZilberPink/TernaryDescent/ThreePoints.lean) proves equivalence with finiteness of optima for $a(Y)-\dim Y$ on every closed input for **all** arithmetic bases of period dimension at most one with the ideal condition. The input can be complex and the variation can have any pure weight and fixed part. In the same file `threePointBound_iff_proper` proves equivalence with the proper-map conclusion on this class at **all** admissible domain levels containing monodromy. That conclusion gives finitely many maximal members and a closed, proper union. Its converse uses a closed period embedding in the tested dimension. Finite coverings in the reduction can introduce monodromy permuting the ideals. The [neat punctured-line theorem](RATIONAL-CURVES.md#variations-of-arbitrary-rank) leaves this test open.

For this test [the 2-adic trace already has finite orbit](SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line), even with permutations and anisotropic forms. The [field of a marked section](COVERS.md#one-reference-group-for-all-algebraic-marks) has degree at most linear in the degree of the mark. The missing bound is on `lossCost`, which measures denominators in the integral lattice.

One number field suffices for the comparison on the square. Adjoin $c$. Conjugation over this field preserves the joint point orbit dimension. The [count](../ZilberPink/BoundaryCount/Conclusion.lean) at denominator cutoff $H$ is $O(H^\eta)$ for every $\eta>0$. The proposed bound would apply at every conjugate. Taking $k\eta<1$ bounds the degree and hence the denominator. The count then gives finiteness. [On an individual complex curve](../ZilberPink/FilteredLie/Curves.lean), it suffices to find $\delta,\epsilon>0$ such that at least $\delta d^\epsilon$ distinct conjugates have lifts of loss at least two with certificates bounded polynomially in $d$. Here $d$ is the degree of the normalized coordinate tuple over the parameter field. See the [relative counting argument](../ZilberPink/FilteredLie/Counting.lean).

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

### Bases of any period dimension

- **Arithmetic bases.** On each $D(f)\subseteq\mathbb C^d$ with algebraic coefficients, test each full ternary weight-zero system with a copy frozen at **each** algebraic parameter separately. Require that algebraic points of orbit loss greater than $d$ are not Zariski dense. This test is [equivalent to the proper-map assertion](../ZilberPink/TernaryDescent/Tests.lean) quantified over **all admissible domain levels** containing monodromy. We have no converse from a neat-only arithmetic assertion.
- **Complex bases.** [`ternaryConjecture_iff_field_bound`](../ZilberPink/TernaryDescent/Tests.lean) uses the connected neat levels of the [sheaf conjecture](../ZilberPink/BKUStatement.lean), restricted by the ideal condition. Test full ternary weight-zero systems on complex principal opens. For each positive-dimensional irreducible closed input $Y$ with $p(Y)=\dim Y$ and each finitely generated field $K\subset\mathbb C$, bound the denominator of the **full point Lie projector** at every [isolated excessive loss](../ZilberPink/RelativeMaximalPoints.lean) in $Y$ with coordinates algebraic over $K$. A separate bound is allowed per system, input and field.

## Prior work and scope

[Baldi, Klingler and Ullmo](https://arxiv.org/abs/2107.08838) formulate the target, including singularity of the period image. [Cattani, Deligne and Kaplan](https://arxiv.org/abs/alg-geom/9402009) prove algebraicity of Hodge loci. For fields of definition compare [Klingler, Otwinowska and Urbanik, Theorem 1.12](https://arxiv.org/pdf/2010.03359#page=5) on weakly non-factor specials, and [Urbanik](https://arxiv.org/abs/2106.09342) on differential equations and jets. For the comparison between analytic counts and numbers of conjugates see [Pila and Zannier](https://people.maths.ox.ac.uk/pila/PilaZannier.pdf).

These Lean results carry no priority claim. For modular curves see [Papas](https://arxiv.org/abs/2611.39180) on curves in $Y(1)^3$ using $G$-functions. For a broader Shimura setting see the [OpenAI preprint](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026). The [manuscript review](../../REVIEW.md) lists separate sources and open comparison problems. These Lean results leave the manuscript's general trace comparison, filtered descent and construction of a family unverified.
