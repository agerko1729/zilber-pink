# What would finish the Lean proof?

**The general conjecture is unproved here.** Its equivalent [classical](ZilberPink/PureVariations/Conjecture.lean) and [coordinate](ZilberPink/BKUStatement.lean) types are `PureVariations.Conjecture` and `BKU.Conjecture` in the namespace `ZilberPink.Coordinates`. The project proves the equivalences and cases below using Lean's standard axioms. It has no term of either type free of additional mathematical hypotheses.

## The route through the counting theorem

The [isolated point criterion](docs/MOVING-POINTS.md) reduces the whole conjecture to weight-zero variations on smooth bases $B$ of positive dimension. The generic Hodge and monodromy Lie algebras agree. There are no invariants of the monodromy Lie algebra, and period dimension equals source dimension on every irreducible closed subvariety. The [actual type](ZilberPink/MovingPeriods/Isolated.lean) imposes additional rank and level restrictions.

Let $a(Y)$ denote the generic Hodge orbit dimension. On these tests $a(B)>\dim B$ and

$$
a(Y)-\dim Y\ \ge\ a(B)-\dim B
\qquad\text{whenever }\dim Y>0.
$$

**It suffices to prove that points with $a(x)<a(B)-\dim B$ are not Zariski dense.**

For the general proper-map problem the [counting theorem](docs/GLOBAL-COUNTS.md#counting-with-tensors-of-unrestricted-order) includes the singularity clause. In positive rank, each maximal atypical member admits a witness in the ordinary fourth tensor power. At exact orbit rank the line determines the connected Hodge domain through the mark. The sum of degrees at length at most $H$ is $O(H^\varepsilon)$ for every $\varepsilon>0$. A family growing as slowly as $\log H$ could still be infinite.

### One open estimate on selected conjugates

On each such base, fix finitely many complex coefficients. For each point of strict drop, find a nonempty finite set $E$ of distinct conjugates under automorphisms fixing these coefficients and acting on the model. If the orbit is infinite, include the point itself. At each selected conjugate require a Hodge line spanned by a nonzero integral tensor in $V_z^{\otimes 4}$ of polarization length at most $(1+A)(1+|E|)^k$. Its stabilizer inside the generic group must have orbit rank $<a(B)-\dim B$. The coefficients and constants $A,k$ are common to the base and variation. The tensor and path used to mark it can vary.

[**BKU.conjecture_iff_fourth_orbits**](ZilberPink/HodgeTensors/Members.lean) proves that the conjecture is equivalent to this estimate on all the stated moving bases. The [count of members with a short witness](docs/GLOBAL-COUNTS.md#counting-with-tensors-of-unrestricted-order) proves sufficiency. A finite family has bounded witnesses, which gives necessity with singletons. The admissible conjugates might be too few for the polynomial bound. No general lower bound on their number is proved.

### Two estimates for whole orbits

The conjecture is also equivalent to both of the following estimates together, universally on these test systems.

1. After fixing finitely many complex coefficients, conjugates of these points on the base still satisfy the strict inequality.
2. Over each finitely generated coefficient field, the denominator, in the integral endomorphism lattice, of the orthogonal projector onto the point's Hodge Lie algebra is bounded polynomially in the joint field degree of its chart coordinates whenever that degree is finite.

The [global counting theorem](docs/GLOBAL-COUNTS.md) bounds total geometric degree under a denominator cutoff. With the two estimates it also bounds the size of the Galois orbits and removes the cutoff. [Known conjugation results](docs/CONJUGATION.md#what-remains) cover some systems. Proving both estimates in general is still an open task. No theorem about the cited comparison preprints appears on the Lean axiom list.

### A criterion using smaller projectors

A [second counting argument](docs/ISOLATION.md#two-arithmetic-estimates) tests finite lists of simple factors on closed inputs. The hypotheses differ from the smooth-base test above. It asks for control of conjugation on a specified sublist, possibly the entire list. For growth with field degree it measures only individual factors losing orbit dimension and dependent pairs losing orbit dimension. **Every** such loss must satisfy the bound. The [polynomial estimate that combines these denominators](docs/PROJECTOR-HEIGHT.md#bounds-from-individual-factors-and-pairs) is unconditional. It applies to positive-dimensional subvarieties too.

When the complex simple monodromy Lie ideals are individually rational and three-dimensional, [no separate conjugation hypothesis is needed](docs/TERNARY.md#bases-of-any-period-dimension). In this case it suffices to prove non-density of algebraic points of excessive loss in the sum of a system with full monodromy Lie algebra and a fixed fiber. Only principal opens defined over the algebraic numbers are tested.

The [residual criterion](docs/ISOLATION.md#residual-estimates) discards certain linked pairs before either test and proves the conjugation inequality on subcollections with enough retained loss. It still leaves both assertions open in general.

## The statement

The source is [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4), with their [proper period map convention](https://arxiv.org/pdf/2107.08838#page=3). The coordinate statement uses a single pure weight, a [sheaf of integral lattices](docs/SHEAVES.md), a polarization and a holomorphic horizontal filtration on a smooth irreducible complex quasi-projective [coordinate model](ZilberPink/SPModelObj.lean).

Let $S$ be the base, $Z$ a [special subvariety](ZilberPink/ImageConclusion.lean) and $\Phi$ the period map at the chosen level. Write $a,b$ for the dimensions of the generic Hodge domains on $S,Z$ and $p,q$ for the dimensions of $\Phi(S),\Phi(Z)$. The numerical test is

$$
a-q < (a-p)+(a-b).
$$

There is no positivity condition on $q$. A special $Z$ also qualifies if **all** of $\Phi(Z)$ lies in the singular locus of $\Phi(S)$. Both tests use the same quotient. The conclusion is finiteness of the maximal qualifying subvarieties under inclusion. It allows smaller ones to be infinite in number.

[Specialness](ZilberPink/BKUSpecialClosure.lean) has two equivalent descriptions at the indicated level. Parallel transport compares the generic group with that of every strict enlargement of $Z$. Equivalently, $Z$ must be an irreducible component of the preimage of the smallest projected Hodge subdomain containing $\Phi(Z)$. This preimage is Zariski closed. The projected subdomain is independent of the generic point and the path used to place its group and orbit. See [BKU, Definition 4.4 and Lemma 4.7](https://arxiv.org/pdf/2107.08838#page=15), which refer to Klingler and Otwinowska, Corollary 4.14. The [combined membership test](ZilberPink/BKUMembership.lean) expresses both atypicality clauses using this component condition.

[Lean proves](ZilberPink/BKUImages.lean) that on a proper map the actual images are closed, the indicated dimensions exist and are unique, and the family agrees with the one computed from regular germs of the reduced period spaces. For any such family the [maximal members](ZilberPink/ClosedAtypicalComponents.lean) are exactly the maximal irreducible closed subvarieties of its union. The union [cannot equal the base](ZilberPink/ClosedAtypicalAnalytic.lean). The missing assertion is that the union is Zariski closed.

<a name="the-open-estimate"></a>

## Uniform projector bounds for pairs

The conjecture is also [equivalent to `PairProjector.ComplexEstimate`](ZilberPink/BKUMain.lean). This uniform bound remains open. Fix a principal open in complex affine $d$-space with $d>0$ and a list of at most $2(d+1)$ distinct irreducible moving systems satisfying the indicated hypotheses. At every point where the orbit dimension of the sum drops by more than $d$, some pair must admit a rational Lie subalgebra certifying a strict drop. One bound on the denominators of the corresponding projectors must work at all such points. Pair and subalgebra may vary. The same list member may be used twice.

The [factor guide](docs/FACTORS.md) gives the hypotheses and the reduction. See also the [restriction to shorter lists and isolated points](docs/ISOLATION.md), a [four-factor example](ZilberPink/RationalCurves/Example.lean) and a [rank-three bound in dimension one](ZilberPink/RationalCurves/Ternary.lean).

## Three choices of scope

[Classical variation inputs](docs/CLASSICAL.md) give the same problem as the first row. The reference level can be recorded by its action on a single stalk. At that level the marked problem counts exactly the same family for every embedding, flat marking and polarization. [Hodge tensor loci](docs/HODGE-CLASSES.md) give a second way to test specialness. No hypothesis about geometric origin or an algebraic filtered connection is imposed.

| Formulation | What Lean proves equivalent to it |
| --- | --- |
| [`BKU.Conjecture`](ZilberPink/BKUStatement.lean) concerns proper period maps at neat finite-index integral levels in the real identity component | The open projector estimate |
| [`AnalyticZilberPink`](ZilberPink/AnalyticZilberPink.lean) uses reduced analytic period closures at arbitrary admissible arithmetic levels | The same estimate |
| [`IntegralHodgeLocusConjecture`](ZilberPink/ZilberPinkStatement.lean) requires dominant algebraic period models and finiteness | The same estimate and existence of the models at the stated levels |

The first equivalence uses [closed embeddings at connected neat levels](ZilberPink/BKUEmbedded.lean) to prove the reverse implication. No general construction of a compactification is needed for the equivalence. At a **fixed** level a [supplied dominant algebraic period model](ZilberPink/ZilberPinkLevel.lean) gives exactly the same atypical family as the analytic one. Singularities need not be preserved on changing levels.

[Existence of models](ZilberPink/GenericLevelImages.lean) is an additional assertion modeled on [Bakker, Brunebarbe and Tsimerman, Theorem 1.1](https://arxiv.org/pdf/1811.12230#page=1). We distinguish levels inside the generic group from domain-preserving arithmetic extensions. [A level of the first kind exists](ZilberPink/ZilberPinkAllLevels.lean) on the original base precisely when its monodromy lies inside the generic group. There is always a level of the second kind. [Some explicit model constructions](docs/MODULAR.md) are unconditional.

The translation uses projective charts and analytic filtrations. It does not give a general equivalence with arbitrary scheme presentations, construct a regular algebraic filtered connection on every input, or treat mixed variations or arbitrary sums across weights. The [scope of the comparison](docs/SHEAVES.md#scope-of-the-level-comparison) and the [input definitions](README.md#statement-and-hypotheses) are part of the mathematical audit.

## An equivalent test using an integral order

For a fiber of a pair $U\oplus W$, form the integral lattice $E=\operatorname{End}_{\mathbb Z}((U\oplus W)_{x,\mathbb Z})$. On its full ring of Hodge endomorphisms use the discriminant of ordinary trace on $E$. The [equivalent open estimate](docs/ORDERS.md#the-missing-arithmetic-bound) asks for a uniform bound on this positive integer for one losing pair at each indicated isolated point. Unconditionally, [bounded discriminant gives finiteness](docs/ORDERS.md#uniformity-when-monodromy-is-full-on-endv), even across all variations of fixed rank on a fixed base with full Lie monodromy on their endomorphism systems. Full monodromy is unnecessary for a fixed variation.

## Two geometric assertions

Another [equivalence](docs/LEVELS.md) asks for finiteness in generic adjoint Hodge level at most two and closedness of the strict Hodge locus when every nonzero rationally simple monodromy ideal has level at least three. These assertions concern different classes of systems. Both remain open here. See also the [test in period dimension zero](docs/GEOMETRIC.md#period-dimension-zero).

## Two unconditional bounds

- For a proper period map, the sum of degrees of maximal atypical members with [full Lie projector denominator](docs/GLOBAL-COUNTS.md) at most $H$ is $O(H^\varepsilon)$ for every $\varepsilon>0$.
- [Two polynomial inequalities](docs/PROJECTOR-HEIGHT.md) between the full Lie projector denominator and intrinsic tensor height. See the [curve](docs/COUNTING.md) and [divisor](docs/SECTIONS.md#counting-divisors) estimates for a different cutoff based on an orbit-loss certificate.

## Unconditional instances

[Prescribed images in two factors](docs/GEOMETRIC.md#finiteness-with-prescribed-images) give finiteness with no tensor bound for weak optima of sums of regular pullbacks of the same weight, and for globally maximal atypical members when the period map is proper at a domain level containing monodromy. On a curve square only finitely many correspondences dominating both factors lose at least two joint monodromy orbit dimensions.

- [Finiteness from transvections](docs/MONODROMY.md#finiteness-from-transvections) in monodromy Lie dimension at most seven. Two commuting transvections with independent increments suffice on any smooth model. One suffices with unipotent generation.
- An [irreducible complex curve in $Y(1)^d$ with a common cusp](docs/DENOMINATORS.md#a-common-cusp-in-any-modular-power) has only finitely many points with at most $d-2$ non-CM isogeny classes if $j_i=x+c_i+o(1/|x|)$ at the cusp with distinct rational $c_i$. For [three slots](docs/DENOMINATORS.md#two-poles-with-unrestricted-third-coordinate), one torsion power ratio at two poles suffices for finite optima regardless of the third coordinate. Both results give [the proper-map conclusion](ZilberPink/ModularCusp/Shifts.lean) with the pointwise modular rank identity.
- For a [complex modular triple with two poles and a CM limit](docs/DENOMINATORS.md#two-poles-and-a-cm-limit), one such boundary point suffices. There is no rate or power-ratio requirement. On Legendre lifts and for compatible variations, there are only finitely many subvarieties optimal for the source defect in each closed input. For the classical $Y(1)^3$ case see [Papas, Theorem 1.5](https://arxiv.org/pdf/2402.09487#page=3).
- [Rational three-dimensional ideals on punctured lines](docs/TERNARY.md#finiteness-from-meridian-powers) when the finite meridians are projectively unipotent except for one unrestricted return or two whose squares pass the same test. Infinity is unrestricted. The conclusion holds at every domain level containing monodromy with a proper period map. The proof also bounds both frozen projector denominators at a loss of at least two orbit dimensions.
- [Finiteness on punctured lines](docs/MONODROMY.md#three-places-per-simple-ideal) with unipotent meridian returns on the moving adjoint and at most three nonidentity returns per simple ideal of dimension at most seven. All ideals must satisfy the bound. The three places can vary by ideal.
- [Elliptic systems on rational curves](docs/RATIONAL-CURVES.md), including the singularity test for a proper map at an arithmetic level.
- [Modular André–Oort](docs/ANDRE-OORT.md), [prescribed isogeny classes](docs/MODULAR-ORBITS.md) and [powers of rational linear forms in every dimension](docs/MODULAR-SECTIONS.md). The last case includes a denominator bound on a dense set at the boundary of strict defect drop.
- [Emptiness when the moving orbit is filled and finiteness on certain sections](docs/MOVING-PERIODS.md).

[Centralizers and relative orbit dimensions](docs/GEOMETRIC.md#centralizers-and-relative-orbit-dimensions) give finiteness for explicitly bounded subfamilies, including a singularity test at proper level. The numerical centralizer inequality cannot hold at period dimension zero if the base has positive period dimension.

### Further cases in small dimension

In [rank four](docs/MONODROMY.md#rank-four), suppose a finite-index subgroup of monodromy preserves a split rational orthogonal form, a rational plane, a complex line or a complex hyperplane. At any arithmetic level containing full monodromy with proper period map, [`BKU.rank_four_locus`](ZilberPink/Monodromy/RankFour.lean) proves finiteness of the maximal atypical members and closedness and properness of their union. Finiteness of optimal subvarieties in each closed subset holds even without the proper-map hypothesis.

The [case theorems](ZilberPink/BKUCases.lean), [monodromy criteria](docs/MONODROMY.md) and [examples](docs/EXAMPLES.md) state their precise rank, dimension, level and properness requirements.

## Results for the arithmetic route

On a complex punctured line, [the entire 2-adic trace function has finite orbit](docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) if each simple monodromy Lie ideal is rational and three-dimensional. Lattice rank at most three or monodromy Lie dimension at most five suffices. In arbitrary rank, [geometric transport](docs/TUBES.md#geometric-transport-at-a-generic-parameter) detects Betti inclusion and [arithmetic transport](docs/TUBES.md#arithmetic-transport-over-one-number-field) identifies the action images at two generic parameters over a common number field. Universal trace finiteness reduces to [two open tests](docs/TUBES.md#what-remains-for-the-full-trace-action).

On an [arithmetic covering curve](docs/COVERS.md#arithmetic-actions-in-the-original-integral-lattice), the same ideal condition gives finite orbit at an algebraic mark. Finite orbit yields an arithmetic action on the original dyadic lattice of the moving adjoint. Its principal subgroup of level four detects the tested Hodge lines in a **generic frame of the curve**. Each algebraic mark has a section over a field of degree at most linear in the joint degree of its chart coordinates.

For the punctured line itself with algebraic punctures and these rational ternary ideals, the [principal Galois sections at one or two algebraic marks](docs/TERNARY.md#arithmetic-invariance-of-the-point-projector) preserve the **point** Hodge Lie projector of the moving adjoint or the joint projector of the two fibers. For the pair, both matrices lie above the same Galois element. The [three-point test](docs/TERNARY.md#arithmetic-bases-of-period-dimension-at-most-one) is equivalent to bounding the denominator of this joint projector at a loss of at least two orbit dimensions. Its invariance gives no such estimate. The [principal sections](docs/TERNARY.md#comparison-with-the-point-group) normalize all intermediate rational Lie algebras containing the grading. When the block forms are compatible, they belong to the point group itself. The reverse comparison from arithmetic invariance to Hodge type is open.

The [tensor order](docs/ADELIC-SPECTRUM.md) has a spectral characterization over number fields. Existence of a minimal modular plane is equivalent to the failure of [one comparison on four legs](docs/ADELIC-SPECTRUM.md#one-comparison-on-four-legs) over the rationals. Its failure remains unproved here.

Such a plane would imply a [height inequality over totally complex number fields](docs/LOCAL-PRICES.md#from-the-square-estimates-to-height-exclusion). Applying the [matrix estimates in Appendix A](docs/MATRIX-VOLUMES.md) to Hodge filtrations still requires identifying the tensor constructions and comparing contributions at different places.

The [section-by-section review](SCOPE.md#the-manuscript-section-by-section) separates the Lean proofs from the conditional manuscript. It lists the gaps in [trace comparison](docs/TRACE.md), [arithmetic realization](docs/REALIZATION.md), [filtered descent](docs/DESCENT.md) and [passage to complex parameters](docs/PARAMETERS.md).

## Inspect the actual types

[Build and audit the library](README.md#run-the-checks). [CheckBKU.lean](CheckBKU.lean) prints the definitions and hypotheses of the principal results. [Audit.lean](Audit.lean) checks the transitive axiom dependencies of every declaration in the project.
