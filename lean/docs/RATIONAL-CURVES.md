# Rationally parametrized curves in powers of the modular line

[Statement of the general conjecture](../THEOREM.md) · [Proofs by topic](README.md)

## The parameter theorem

The direct statement is `Legendre.ModularValuation.RationalImage.finite_two_conditions` in the namespace `ZilberPink`. Run `lake build ZilberPink.RationalCurves.Parameters` from `lean/` to build it.

Fix nonconstant rational functions $f_1,\ldots,f_k$ with complex coefficients. Suppose that for each pair of distinct coordinates and each positive determinant $N$, the corresponding Hecke relation fails at some parameter where both functions are defined. The parameter witnessing this can depend on the pair and on $N$.

[Only finitely many parameters outside the poles](../ZilberPink/RationalCurves/Parameters.lean) satisfy any of the following conditions.

* Two distinct coordinates are singular moduli.
* One coordinate is a singular modulus and there is a Hecke match between two other coordinates.
* There are Hecke matches in two distinct unordered pairs of coordinates, which may share one coordinate.

The determinant may vary with the point. Equal values count as a match. A [singular modulus](../ZilberPink/AndreModularBranch.lean) is the classical $j$-invariant at an imaginary quadratic point of the upper half-plane. Here *ordinary* means non-CM. The [formal correspondence](../ZilberPink/CMHeckeValues.lean) uses integral two-by-two matrices of positive determinant acting on periods. It permits nonprimitive matrices. For the bounds below we can choose a determinant, so there is no assertion about the size of every matrix giving a match.

## Variations and fixed factors

There is a second statement with **no independence or nonconstancy assumption**. The rank drop is measured relative to the generic rank of each irreducible input. Specifying two pairs would give a different test in the presence of generic relations.

| Lean theorem | Conclusion |
| --- | --- |
| [`RationalImage.rational_curve`](../ZilberPink/RationalCurves/Finiteness.lean) | With [`MatchCurve.finite_over`](../ZilberPink/PlaneCurves/Criterion.lean), finiteness of optima on every irreducible Legendre lift inside the preimage of the Zariski closure of the parametrized image. Values missed by the affine parametrization are allowed. |
| [`RationalImage.rational_system`](../ZilberPink/RationalCurves/Finiteness.lean) | The modular variation associated to the given upper-half-plane charts satisfies the pullback finiteness statement. The base may have any dimension. |
| [`RationalImage.rational_proper`](../ZilberPink/RationalCurves/Finiteness.lean) | Finiteness of maximal atypical subvarieties, including the singular-image clause, and the assertion that their union does not exhaust the base. Requires a proper period map, an admissible arithmetic level and equality of the pointwise orbit rank with the number of ordinary Hecke classes. |
| [`RationalImage.rational_projectors`](../ZilberPink/RationalCurves/Finiteness.lean) | Under the same rank identification for the sum $V$, a single bound works at all points of a fixed irreducible input $Y$ where the pointwise orbit rank is less than $a(Y)-\dim Y$. Here $a(Y)$ is the generic domain dimension and $\dim Y$ is the source dimension. The certifying pair may vary and may use one summand twice. |

For the last three results, at every point one parameter must produce all the given invariants. No regularity of a choice of parameter is required. One can instead apply the [closure criterion](../ZilberPink/PlaneCurves/Criterion.lean) to the first theorem. Constants and repeated functions are allowed. The [earlier proof for monic rational polynomials](COMMON-POLE.md) uses fewer ingredients.

## Elliptic variations on a punctured line

Let $P\subset\mathbb C$ be any finite set. Take a finite direct sum of polarizable integral weight-one variations of elliptic type on $\mathbb C\setminus P$. No independence, motion or arithmetic hypothesis is required.

* [§9 of the manuscript](../../main.tex) distinguishes a dimension inequality from containment in the singular locus of the period image. [`BKU.elliptic_line`](../ZilberPink/RationalCurves/Line.lean) proves finiteness of the maximal atypical subvarieties for the union of those two tests. Their union is a proper subset of the base. As in the general statement, choose an arithmetic level containing monodromy and assume that the period map there is proper.
* At **any** such input, `BKU.finite_elliptic_line_exceptions` gives finiteness of all points where the domain dimension drops by at least two. This second theorem needs neither a level nor properness.

To see why the parameter condition is automatic, use the [elliptic presentation](../ZilberPink/EllipticModularSystems.lean) and [rationality on the punctured line](../ZilberPink/ModularDescentRational.lean) for each invariant. Cancelling common polynomial factors introduces no poles on the base. The pullback finiteness theorem above then applies with the affine coordinate as the common parameter. The proof yields finiteness of optima on every closed input and after regular pullback.

## Higher-dimensional bases

[The divisor theorem](SECTIONS.md#finiteness-without-a-cutoff) for these families imposes no bound on the joint period dimension. The full conclusion below uses period dimension at most one.

For a sum of systems of **one pure weight**, impose the rank bound of two only on summands with positive period dimension. Summands of period dimension zero may have arbitrary rank. [`rank_two_line`](../ZilberPink/RationalCurves/RankTwo.lean) gives finiteness of optima after any regular pullback from a punctured line. No elliptic presentation needs to be supplied.

More generally let a smooth complex base $S$ admit a regular map with dense image from a principal open of an affine space. Suppose the period dimension of the **joint** variation is at most one. Under the same individual rank bound, [`BKU.rank_two_period_curve`](../ZilberPink/RationalCurves/RankTwo.lean) gives the full atypical-locus conclusion at a proper arithmetic level. Here there can be positive-dimensional fibers, so finiteness of the maximal subvarieties need not mean finiteness of individual points.

Positive period dimension in rank at most two forces adjacent Hodge labels. A common Tate twist gives elliptic type to the moving summands and preserves the orbit dimension of their sum. To include stationary factors it suffices to adjoin [one frozen fiber](../ZilberPink/FrozenOneOptima.lean) of the moving sum at a time.

The [reduction to a punctured line](../ZilberPink/RationalCurves/Unirational.lean) works for variations of arbitrary rank. If the period is nonconstant, join two points of the dominating open with distinct periods and omit the finitely many parameters outside the open. When the period dimension is one, [the restricted family realizes all but finitely many values](../ZilberPink/PeriodFactorCofinite.lean) in the actual period image. [Finiteness of optima is equivalent](../ZilberPink/PeriodFactorOptima.lean) for the two families. No uniform bound as the line varies is needed.

## Weight zero and the open estimate

The factors in [`PairProjector.ComplexEstimate`](../ZilberPink/PairProjectorComplex.lean) have weight zero. Their [allowed ranks](../ZilberPink/IrredFactorsList.lean) are 3, 6 or at least 8. A rank-two case alone would cover none of them.

[`PairProjector.unipotent_ternary_principal`](../ZilberPink/RationalCurves/Ternary.lean) proves the exact projector conclusion on a principal open of the complex affine line when each moving summand has rank three and its monodromy group is generated by unipotent elements. There is no list size or independence restriction. The more general `split_ternary_principal` assumes an invariant reference lattice with ternary polarization proportional, in its coordinates, to the split quadratic form $v_0v_2-v_1^2$. It applies on every irreducible closed input. These statements allow additional weight-zero summands of period dimension zero and arbitrary rank.

* A [nonscalar projectively unipotent generator](../ZilberPink/SpinLiftCriterion.lean) supplies a rational isotropic vector. Positive period dimension rules out scalar monodromy. The [square-trace test](../ZilberPink/SpinLiftGenerators.lean) supplies one integral lattice for the whole group. More generally, it suffices that the original polarization be rationally isotropic and that each generator $g$ satisfy [the trace condition](../ZilberPink/SpinLiftTrace.lean) $1+\det(g)\operatorname{tr}(g)=t^2$ for some **nonzero** $t\in\mathbb Q$.
* In split lattice coordinates, the highest Hodge line lies on a conic. [Local roots](../ZilberPink/SpinSquareRoots.lean) give oriented upper-half-plane charts with integral transitions. The elliptic endomorphism variation locally represents the ternary system on its trace-zero part. [Finiteness transfers](../ZilberPink/RationalCurves/Ternary.lean) to the sum, incorporating stationary factors by the frozen-fiber test. Surjective pullback connects the two models of a punctured line.

[`PairProjector.neat_ternary_principal`](../ZilberPink/RationalCurves/Ternary.lean) proves the bound when each moving rank-three summand has neat monodromy. The [meridian argument](#variations-of-arbitrary-rank) proves the generating-set hypothesis in this case. Without neatness, quasi-unipotence at the punctures alone does not give that hypothesis. Passing to a finite cover may change the genus.

### A nonempty four-factor test

[`PairProjector.exists_split_matching`](../ZilberPink/RationalCurves/Example.lean) exhibits a principal open, a point and a list of **four distinct irreducible factors** satisfying all the hypotheses of the [sharp matching test](COUNTING.md#a-smaller-test-for-the-open-projector-bound). The generic joint orbit dimension is four and the dimension at the point is two. Each singleton has loss zero, each of two disjoint pairs has loss one and every proper sublist has loss at most one. The same bound from `split_ternary_principal` applies at all points of positive excess for that list.

Prescribe four non-CM Legendre parameters in distinct Hecke classes at one point and two ordinary classes each repeated twice at another. First lift each parameter through $\lambda(s)=4s^2/(1+s^2)^2$. Interpolate the lifts by affine functions and remove every pole and every preimage of 0 or 1 under the resulting Legendre maps. The global square roots of $\lambda$ and $1-\lambda$ put each elliptic monodromy group in [principal level four](../ZilberPink/NeatMarkerFour.lean). Pass **separately** to each [moving adjoint](../ZilberPink/RationalCurves/Adjoint.lean). Its integral lattice identifies with the traceless two-by-two matrices and the polarization there is $2(v_0v_2-v_1^2)$. Irreducibility and preservation of the simultaneous orbit dimensions are proved.

This construction verifies split lattices and neat monodromy for each of the four factors. [Neatness implies unipotent generation](../ZilberPink/RationalCurves/Neat.lean) on this base. The example is for the projector estimate. It does not supply a neat arithmetic level and proper period map for the joint system.

## Variations of arbitrary rank

The [three-place test](MONODROMY.md#three-places-per-simple-ideal) derives rationality of small simple ideals from their peripheral actions. The [transvection test](MONODROMY.md#finiteness-from-transvections) gives a second criterion using the original lattice.

See also the [arithmetic period-one criterion](TERNARY.md#arithmetic-bases-of-period-dimension-at-most-one), which tests the three-punctured sphere without assuming neat monodromy. Lean proves [finiteness on that sphere](TERNARY.md#a-proved-case-on-the-three-punctured-sphere) for loop-invariant rational ternary ideals with rational null vectors.

[`BKU.neat_ternary_ideals`](../ZilberPink/RationalCurves/Ideals.lean) has the level and properness hypotheses of [`BKU.Conjecture`](../ZilberPink/BKUStatement.lean). On a punctured complex line impose one additional condition on the variation. In a [monodromy splitting](../ZilberPink/MOSplit.lean), each minimal nonzero complex ideal of the moving monodromy Lie algebra must have dimension three and be [defined over the rationals](../ZilberPink/SpinDimensionIdeals.lean). The splitting [exists on every smooth base in the model](../ZilberPink/NFMonodromy.lean). Rationality is tested separately on each ideal.

Then there are only finitely many maximal atypical subvarieties, and their union is a proper subset of the base. Both the dimension and singularity criteria are included. The rank and pure weight of the integral variation are unrestricted.

* [Neatness](../ZilberPink/ConnectedLevelData.lean) means that for each group element the subgroup generated by its complex eigenvalues has no nontrivial torsion. On a punctured line, [meridians around the finite punctures generate the loop image](../ZilberPink/SpinLiftCircuit.lean). Each is [quasi-unipotent](../ZilberPink/ZKPuncture.lean). Neatness makes all its eigenvalues one. Thus the actual monodromy group [has unipotent generators](../ZilberPink/RationalCurves/Neat.lean).
* [Unipotent generation](../ZilberPink/RationalCurves/Monodromy.lean) also suffices at a possibly non-neat arithmetic level containing monodromy, with a proper period map there. This is `BKU.unipotent_ternary_ideals`. The condition passes to the moving adjoint. Each unipotent generator joins the identity by a continuous path of bracket automorphisms, hence preserves each simple ideal.
* Invariant rational ideals yield saturated integral subsystems. Their inclusions span rationally, enough for a rational right inverse in the Hodge comparison. [Adjoining the period-zero complement](../ZilberPink/RationalCurves/Ideals.lean) in the generic adjoint preserves orbit dimensions on every irreducible input. There is no assumption of an integral decomposition of the original system.

### Restriction to a line

Under the same ideal condition [`BKU.ternary_period_curve`](../ZilberPink/RationalCurves/Ideals.lean) gives the proper-map conclusion on a smooth base dominated by a regular map from an affine principal open, if the period dimension is at most one. The monodromy group can be neat or generated by unipotents. The proof of finiteness of optima only needs the corresponding test on the moving adjoint.

The two cases require different orders of construction.

- With unipotent generators, construct the invariant split lattices on the base first. These [pull back](../ZilberPink/RationalCurves/Ternary.lean) under every regular map. A subgroup need not inherit unipotent generation.
- With neat monodromy, [each simple ideal is invariant](../ZilberPink/RationalCurves/Neat.lean). Some positive power of any monodromy element preserves the ideal. Under neatness, an eigenvector of that power is an eigenvector of the element. This rules out moving the ideal into its Killing complement. Neatness passes to the moving adjoint, subsystems and pullbacks. On the chosen punctured line the meridian argument now supplies unipotent generators for the subsystems that still move.

### Sums with one-dimensional moving domains

[`BKU.small_domains_line` and `BKU.small_domains_period_curve`](../ZilberPink/RationalCurves/SmallDomains.lean) dispense with the ideal condition. Take a finite direct sum in one pure weight. Require [the dimension contributed by monodromy](../ZilberPink/BKUFiberBranchMoving.lean) to be at most one in each summand of positive period dimension. Allow arbitrary ranks and period-zero summands. Suppose the **joint** monodromy group is neat or generated by unipotents. At an arithmetic level with proper period map the same two atypical-locus conclusions follow on a punctured line, or on a base dominated by an affine principal open if the joint period dimension is at most one. There is no bound of one on the dimension of the joint Hodge domain.

The monodromy orbit rank of a variation is the dimension of its algebraic monodromy Lie algebra modulo the intersection with the flag stabilizer Lie algebra. It equals the generic domain dimension of the moving adjoint. On pullback it can only decrease. For a positive-period summand with monodromy orbit rank one, the grading acts with rank two on the moving Lie algebra. Two vectors spanning the image, together with their bracket, span an ideal. The Killing complement of this ideal lies in the kernel of the grading, hence in the flat ideal. [Unipotent generation forces the flat ideal to vanish](../ZilberPink/GaugeRigidityLoops.lean), so the moving adjoint has rank three. The proof retains the fixed part of each summand separately.

For arbitrary variations on a punctured line at the levels in the conjecture, [this result removes four-system cases from the remaining finiteness tests](COUNTING.md#what-remains-on-a-punctured-line). No condition on the Lie ideals is imposed for that reduction.

## Arithmetic of a single match

Let $f,g$ be nonconstant complex rational functions with no fixed Hecke relation identically satisfied. At a common parameter outside their poles, put $x=f(t)$ and $y=g(t)$. Suppose $x$ is algebraic and the two values are Hecke-related. Write $d_x=[\mathbb Q(x):\mathbb Q]$.

[`ComplexRatio.first_height`](../ZilberPink/RationalCurves/Height.lean) gives constants $C,e$ depending only on $f,g$ such that

$$
h(x)\le C\, d_x^e .
$$

Here $h$ is the absolute logarithmic Weil height. Neither $t$ nor the coefficients need be algebraic. The bound includes singular moduli and has no exceptional values. The constants are ineffective. A single match may be a typical intersection. The height statement alone does not assert that all such parameters are finite.

In the same file, `polynomial_level` gives a match of determinant at most $C'd_x^{e'}$. The theorem `finite_degree` shows that for each fixed $D$ only finitely many **matched pairs** have $d_x\le D$. This follows from the determinant bound and the finiteness of the intersection at each fixed determinant.

### Proof outline

1. **Simultaneous specialization.** [Specialize the coefficients and Bézout identities](../ZilberPink/ModularCurves/Functions.lean) to algebraic numbers, preserving the two degrees. Every algebraic pair of values lifts on the new parametrization except possibly one pair coming from infinity. If the specialized curve satisfies one fixed Hecke relation identically, that relation catches all of those pairs. On the original independent curve it has only finitely many solutions. This case and the possible exceptional pair can be included by increasing the constant.
2. **The common number field.** [Adjoin the specialized coefficients and a specialized parameter](../ZilberPink/RationalCurves/Fields.lean) to $\mathbb Q(x)$. The new parameter solves the equation for the first invariant. The resulting field contains both values and has degree at most a fixed multiple of $d_x$. [Unequal degrees](../ZilberPink/ModularCurves/RationalHeight.lean) give a height gap. For equal degrees write the two shifted values as $X=P/R$ and $Y=Q/T$, where the classical invariants are $X+768$ and $Y+768$.
3. **Normalize the discriminant.** For a matrix $A$ with bottom row $(c,d)$, multiply the [ratio](../ZilberPink/NodeHeckeNorm.lean) $\Delta(A\tau)/((c\tau+d)^{12}\Delta(\tau))$ by $N^{12}R/T$. [Estimates in both charts of the parameter line](../ZilberPink/RationalCurves/Weights.lean) give a fixed integer clearing the multiplier and a bound $O_{f,g}(N^{12})$ on the absolute values of all its conjugates. This normalization is where the parametrization matters. At an ordinary match the multiplier belongs to the parameter field. [Monodromy](../ZilberPink/HeckeRatio/Monodromy.lean) and [countability on the lifted curve](../ZilberPink/RationalCurves/Markings.lean) exclude eventual constancy of $(R/T)\Delta(w)/\Delta(z)$ for any choices of lifts $z,w$ at a common pole on the independent specialized curve. Choosing both period branches to tend to the cusp gives a germ extending analytically across the puncture.
4. **Bound proximity to the poles.** At a common pole, use [logarithms of the leading units](../ZilberPink/RationalCurves/Poles.lean) and [truncated discriminant identities](../ZilberPink/RationalCurves/Common.lean). At a pole with a finite target, use separation of an algebraic approximation from the [complex period discriminant](../ZilberPink/EllipticPeriods/VectorBound.lean) and from its [finite-place truncations](FINITE-DISCRIMINANT.md). At a finite place, excessive proximity to the pole forces the limiting shifted invariant outside the valuation ring. This already excludes integral limits. For nonintegral limits the proof then applies the truncation estimate. Translation and inversion cover every pole.
5. **Absorb the determinant.** The [conjugate bounds](../ZilberPink/RationalCurves/Archimedean.lean) and [denominator bounds](../ZilberPink/RationalCurves/Clearing.lean) cost a polynomial in $d_x(1+\log N)$ plus $O_\varepsilon(N^\varepsilon)$ in logarithmic height. The [product formula and least-determinant estimate](../ZilberPink/HeckeRatio/Absorption.lean) absorb this last term for small enough $\varepsilon$. [Singular moduli](../ZilberPink/QuadraticSum/Height.lean) have height $O_\varepsilon(d_x^\varepsilon)$ by a separate argument.
6. **Pass from heights to finiteness.** The [incidence count](COUNTING.md) handles simultaneous rank loss on arithmetic curves. The [transfer to complex inputs](../ZilberPink/PlaneCurves/Criterion.lean) uses projections, the finite modular lifts and closure. Independently, [the height cutoff for elliptic sums](../ZilberPink/ModularCurves/ComplexHeight.lean) now holds on smooth complex model curves without a stability assumption on the model.

## What remains

The [reciprocal projection theorem](DENOMINATORS.md#reciprocal-projections-in-three-coordinates) settles some additional cases of the tests below.

The [reduction](../ZilberPink/PlaneCurves/Remaining.lean) is an equivalence, `CurveFiniteness ↔ HigherTriples ∧ HigherPairs`. Both tests concern irreducible model curves over the algebraic numbers with all selected coordinates moving and full generic orbit rank. They ask for finiteness at ordinary matches. The triple has two matches with a shared coordinate. In four coordinates the matches are disjoint.

Every pair in the triple, and both indicated pairs in the quadruple, must satisfy all of the following restrictions.

* Its projection lies in no [closure of a rationally parametrized image](../ZilberPink/RationalCurves/Projection.lean).
* It satisfies an irreducible plane equation with bidegree $(d,d)$ for some $d\ge2$ and total degree strictly greater than $d$.

The reductions also use the [height estimate for a plane equation with both extreme pure powers](../ZilberPink/HeckeRatio/Matches.lean). A separate [two-match test](../ZilberPink/PlaneCurves/TwoMatches.lean) uses explicit equations with integral and incompatible CM limits. There is no proof here for all remaining projections. Even proving both tests would leave the uniform projector estimate for general integral variations unresolved.

## Prior work

[Habegger, Theorem 1.1](https://math.ac.vn/uploads/files/1001043.pdf#page=2) bounds heights on curves of unequal projection degrees by a logarithm of the cyclic level. [Habegger and Pila, Theorems 1–2 and Lemma 4.2](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=14) use asymmetry or a CM condition in unlikely intersections. [Daw and Orr, Theorems 1.3 and 1.8](https://arxiv.org/pdf/2208.06338#page=4) give finiteness and a height estimate using two modular relations for curves passing through the simultaneous cusp. The degree bound here does not establish the logarithmic bound in the level conjectured in full generality.

Related ingredients include [Siegel's lower bound](https://doi.org/10.4064/aa-1-1-83-86) for quadratic $L$-values, [Pazuki's isogeny height estimate](https://arxiv.org/pdf/1611.01094#page=1) and [Bertrand's quantitative work on modular functions](https://www.numdam.org/article/AST_1979__61__29_0.pdf#page=4). The Lean proofs derive the [quadratic character estimate](../ZilberPink/QuadraticSum/Lower.lean), [height comparison](../ZilberPink/CommonPole/HeckeHeight.lean) and two separation estimates in the forms used here.

For curves in $Y(1)^3$, see [Pila, Theorem 1.4](https://arxiv.org/pdf/1508.05050#page=4) for the transcendental case and the preprints by [Papas](https://arxiv.org/abs/2611.39180) and [Jaswal](https://manvirjaswal.github.io/papers/zilber-pink-y13/). [Aslanyan, Eterović and Fowler, Theorem 1.1](https://arxiv.org/pdf/2509.03160#page=1) prove non-density for Hodge-generic inputs of dimension $d$ when no projection to $d+2$ coordinates is definable over $\overline{\mathbb Q}$.

[OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorems 1.1–1.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L230-L251) states a much broader bound for optima and an algorithm for listing them. The [corresponding Lean library](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean) is independent of this project. None of these works supplies a Lean axiom here. No claim of mathematical priority is made.
