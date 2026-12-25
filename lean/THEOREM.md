# What would finish the Lean proof?

**The project has no unconditional proof of the general conjecture.** It has an [exact statement](ZilberPink/BKUStatement.lean), a [proved equivalence](ZilberPink/BKUMain.lean) with one open estimate and [unconditional special cases](ZilberPink/BKUCases.lean). An unconditional proof would give a Lean term of type `ZilberPink.Coordinates.BKU.Conjecture` with no extra mathematical premises.

Any one of the following would suffice. Lean proves each equivalent to the formal conjecture.

- [A polynomial denominator bound in the field degree of optimal points](docs/GLOBAL-COUNTS.md#two-open-arithmetic-tests), together with strict defect drop under conjugation for the [remaining variations](docs/CONJUGATION.md#what-remains).
- [An alternative point estimate and conjugation test on whole smooth bases](docs/MOVING-PERIODS.md#an-equivalent-test-on-whole-smooth-bases) after adjoining a single fiber of a weight-zero system. All irreducible inputs on each such base have full period dimension.
- [Stability of the family of maximal atypical members and a polynomial bound in orbit size times geometric degree](docs/CONJUGATION.md#arithmetic-and-geometric-degree-together), over one finitely generated field.
- [Non-density in period dimension zero](docs/GEOMETRIC.md#period-dimension-zero) for all weight-zero systems. It is enough to consider maximal numerical special subvarieties of the generic fiber dimension.
- [A uniform bound on projector denominators](#the-open-estimate) for one pair of moving factors with a drop in orbit dimension. The [isolated-point version](docs/ISOLATION.md) restricts the inputs, number of factors and Hodge levels.
- [A uniform bound on trace discriminants](#an-equivalent-test-using-an-integral-order) for such a pair at isolated points.

## The statement

The source is [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4), with their [proper period map convention](https://arxiv.org/pdf/2107.08838#page=3). The formal statement uses a single pure weight, a [sheaf of integral lattices](docs/SHEAVES.md), a polarization and a holomorphic horizontal filtration on a smooth irreducible complex quasi-projective [coordinate model](ZilberPink/SPModelObj.lean).

Let $S$ be the base, $Z$ a [special subvariety](ZilberPink/ImageConclusion.lean) and $\Phi$ the period map at the chosen level. Write $a,b$ for the dimensions of the generic Hodge domains on $S,Z$ and $p,q$ for the dimensions of $\Phi(S),\Phi(Z)$. The numerical test is

$$
a-q < (a-p)+(a-b).
$$

There is no positivity condition on $q$. A special $Z$ also qualifies if **all** of $\Phi(Z)$ lies in the singular locus of $\Phi(S)$. Both tests use the same quotient. The conclusion is finiteness of the maximal qualifying subvarieties under inclusion. It allows smaller ones to be infinite in number.

[Specialness](ZilberPink/BKUSpecialClosure.lean) has two equivalent descriptions at the indicated level. Parallel transport compares the generic group with that of every strict enlargement of $Z$. Equivalently, $Z$ must be an irreducible component of the preimage of the smallest projected Hodge subdomain containing $\Phi(Z)$. This preimage is Zariski closed. The projected subdomain is independent of the generic point and the path used to place its group and orbit. See [BKU, Definition 4.4 and Lemma 4.7](https://arxiv.org/pdf/2107.08838#page=15), which refer to Klingler and Otwinowska, Corollary 4.14. The [combined membership test](ZilberPink/BKUMembership.lean) expresses both atypicality clauses using this component condition.

[Lean proves](ZilberPink/BKUImages.lean) that on a proper map the actual images are closed, the indicated dimensions exist and are unique, and the family agrees with the one computed from regular germs of the reduced period spaces. For any such family the [maximal members](ZilberPink/ClosedAtypicalComponents.lean) are exactly the maximal irreducible closed subvarieties of its union. The union [cannot equal the base](ZilberPink/ClosedAtypicalAnalytic.lean). The missing assertion is that the union is Zariski closed.

## Two geometric assertions

```lean
BKU.conjecture_iff_levels :
  BKU.Conjecture ↔ BKU.LowConjecture ∧ BKU.HighAlgebraicity
```

[This equivalence](ZilberPink/OrbitLoss/Conjecture.lean) treats the universal conjecture, including variations with factors of different levels. **Both assertions are open here.** The first restricts the conjecture to generic Mumford–Tate Lie algebras with all adjoint indices of absolute value at most two. The second asks for Zariski closedness of the full strict Hodge locus when each nonzero rationally simple ideal of connected monodromy has level at least three. The latter has no properness or neatness assumption. The two level conditions need not exhaust the possibilities for an individual variation.

The [guide to the proof](docs/LEVELS.md) explains the source-codimension inequality, the role of fixed factors and excessive fiber dimension, and smaller equivalent tests on single systems, pairs and short lists.

## The open estimate

In the namespace `ZilberPink.Coordinates` the proved equivalence reads

```lean
BKU.conjecture_iff_projectors :
  BKU.Conjecture ↔ PairProjector.ComplexEstimate
```

Fix a principal open of complex affine space of dimension $d>0$ and a list of at most $2(d+1)$ of the specified irreducible moving systems. At a point where the orbit dimension of their sum drops by more than $d$, **some pair** of list members must admit a rational Lie subalgebra certifying a strict drop. One integer bound must work for the denominators of the corresponding orthogonal projectors at **every** such point. The list has no repetitions. The certifying pair can use the same member twice, and both the pair and the subalgebra can vary with the point. [Exact estimate and proof of the reduction](docs/FACTORS.md).

[Lean proves this bound in dimension one](ZilberPink/RationalCurves/Ternary.lean) if every moving factor has rank three and admits a split integral reference lattice. In rank three, monodromy that is neat or generated by unipotents suffices. The statement imposes no list length bound. The [transfer to elliptic variations](docs/RATIONAL-CURVES.md#weight-zero-and-the-open-estimate) is essential here since the factors in the general estimate have weight zero and rank at least three.

[A sharper equivalent test](docs/COUNTING.md#a-smaller-test-for-the-open-projector-bound) further restricts list sizes. At size $2(d+1)$, it suffices to treat points where every subset of factors loses exactly one dimension per intact pair of a single perfect matching.

In dimension one, [a verified example](ZilberPink/RationalCurves/Example.lean) meets the maximum-size test with four distinct split rank-three factors, each with neat monodromy. The joint dimension drops from four to two. Removing any one member makes the loss too small for the test. The bound holds on the entire excess locus of this list.

On **any punctured complex line** and at the levels of the conjecture, [`BKU.neat_line_iff_short`](ZilberPink/RationalCurves/ShortLists.lean) reduces the original assertion for a fixed variation to finiteness of [specified loci on at most three systems](docs/COUNTING.md#what-remains-on-a-punctured-line). Each remaining test involves a moving system of generic domain dimension at least two. The three-system test requires a simultaneous loss of one on that system and one on the other two taken together. Their finiteness is open. Neither passing to an arbitrary curve nor dropping the level hypotheses is justified by this result.

The strict inequality matters. [Lean gives a counterexample](ZilberPink/BKUSharp.lean) on a one-dimensional principal open, with at most two distinct irreducible moving factors and generic orbit dimension two. A uniform denominator bound exists at losses of two but fails if loss one is admitted. In the [reciprocal Legendre pair](ZilberPink/BKUBorderline.lean) the points of loss exactly one are Zariski dense. A uniform bound on even one certifying pair per point would contradict this density.

The [arithmetic route](docs/ARITHMETIC.md) separates estimates at algebraic points from the [residual comparison](docs/JOINT.md) and the passage to complex parameters. The route closest to the manuscript takes moving realizations and finiteness on powers. These premises are unproved in general. Lean [refutes an older unrestricted hypothesis](ZilberPink/BKUPowerObstruction.lean). The [guide by topic](docs/README.md) traces the separate comparisons to the [manuscript review](../REVIEW.md).

For [rationally simple monodromy](docs/GEOMETRIC.md), the atypical locus of positive period dimension is non-dense under the formal level and properness hypotheses. At monodromy level above two the union of all proper special members of positive period dimension is a proper finite union. For neat monodromy in general, a finite list of auxiliary period maps describes all source optima as fiber components on smooth pieces. Finiteness holds for members where commuting monodromy directions move the Hodge flag in at most one dimension.

[The criterion in period dimension zero](docs/GEOMETRIC.md#period-dimension-zero) applies to fixed and moving parts together. For neat monodromy, finiteness of source optima in every closed input is equivalent to non-density of a finite list of auxiliary loci per irreducible input. With a stable model and descent of all special subvarieties, it suffices to test algebraic points of the images on algebraic inputs. Universally, non-density of the specified period-zero numerical maxima is equivalent to the full formal conjecture. That non-density remains unproved.

For every size bound on [Legendre powers](docs/MODULAR-INDICES.md), finiteness of source optima on all complex closed inputs is equivalent to an arithmetic bound on one matching non-CM pair per residual optimal point. This index estimate remains unproved here. Lean proves non-density of the unlikely locus in affine modular invariant coordinates under the [geometric genericity hypotheses](docs/MODULAR-INDICES.md#geometrically-generic-inputs) of Aslanyan, Eterović and Fowler.

[Sums of powers](docs/MODULAR-INDICES.md#sums-of-powers) give unconditional finiteness at source defect at most two, and in every closed input of a regular pullback with image orbit dimension at most three. [A criterion for general modular finiteness](docs/MODULAR-INDICES.md#an-affine-polynomial-criterion) asks for a polynomial over $\overline{\mathbb Q}$ separating the unlikely algebraic tuples from a general point of each arithmetic input of full rank.

For any fixed variation and closed input, the [global count](docs/GLOBAL-COUNTS.md) of source or period optima of full Lie projector denominator at most $H$ is finite, and the sum of their geometric degrees is $O_\varepsilon(H^\varepsilon)$ for every $\varepsilon>0$. A proper period map at a domain level containing monodromy gives the same bound for maximal atypical members in the base, including period dimension zero and the singular-image clause. No denominator bound independent of $H$ follows.

[Two arithmetic tests](docs/GLOBAL-COUNTS.md#two-open-arithmetic-tests) together are equivalent to the universal conjecture. On specified inputs, conjugates must retain a strict defect drop and optimal point denominators must be polynomially bounded in the relative field degree. Both tests remain open in general. In Legendre powers a [polynomial index or height bound](docs/MODULAR-INDICES.md#polynomial-bounds-in-the-field-degree) suffices for finiteness of the selected optima.

[André–Oort in Legendre powers](docs/ANDRE-OORT.md) removes all cutoffs for optimal simultaneous CM points and proves finiteness of all optima on inputs of defect at most one. For regular pullbacks with period defect at most one, the numerical conclusion holds. For the full conclusion at a level with proper period map it suffices that the components over the singular locus have period dimension zero. [Modular Mordell–Lang](docs/MODULAR-ORBITS.md) strengthens the pullback result by imposing the defect bound only after deleting constant coordinates of the image closure. The same properness and singularity hypotheses apply. The general discriminant bound is still open.

## Three choices of scope

| Formulation | What Lean proves equivalent to it |
| --- | --- |
| [Proper period maps](ZilberPink/BKUStatement.lean) at neat finite-index integral levels in the real identity component | The open projector estimate |
| [Reduced analytic period closures](ZilberPink/AnalyticZilberPink.lean) at arbitrary admissible arithmetic levels | The same estimate |
| [Existence of dominant algebraic period models and finiteness](ZilberPink/ZilberPinkStatement.lean) | The same estimate and existence of the models at the stated levels |

The first equivalence uses [closed embeddings at connected neat levels](ZilberPink/BKUEmbedded.lean) to prove the reverse implication. No general construction of a compactification is needed for the equivalence. At a **fixed** level a [supplied dominant algebraic period model](ZilberPink/ZilberPinkLevel.lean) gives exactly the same atypical family as the analytic one. Singularities need not be preserved on changing levels.

[Existence of models](ZilberPink/GenericLevelImages.lean) is an additional assertion modeled on [Bakker, Brunebarbe and Tsimerman, Theorem 1.1](https://arxiv.org/pdf/1811.12230#page=1). We distinguish levels inside the generic group from domain-preserving arithmetic extensions. [A level of the first kind exists](ZilberPink/ZilberPinkAllLevels.lean) on the original base precisely when its monodromy lies inside the generic group. There is always a level of the second kind. [Some explicit model constructions](docs/MODULAR.md) are unconditional.

The translation uses projective charts and analytic filtrations. It does not give a general equivalence with arbitrary scheme presentations, construct a regular algebraic filtered connection on every input, or treat mixed variations or arbitrary sums across weights. The [scope of the comparison](docs/SHEAVES.md#scope-of-the-level-comparison) and the [input definitions](README.md#statement-and-hypotheses) are part of the mathematical audit.

## An equivalent test using an integral order

For a fiber of a pair $U\oplus W$, form the integral lattice $E=\operatorname{End}_{\mathbb Z}((U\oplus W)_{x,\mathbb Z})$. On its full ring of Hodge endomorphisms use the discriminant of ordinary trace on $E$. The [equivalent open estimate](docs/ORDERS.md#the-missing-arithmetic-bound) asks for a uniform bound on this positive integer for one losing pair at each indicated isolated point. Unconditionally, [bounded discriminant gives finiteness](docs/ORDERS.md#uniformity-when-monodromy-is-full-on-endv), even across all variations of fixed rank on a fixed base with full Lie monodromy on their endomorphism systems. Full monodromy is unnecessary for a fixed variation.

## Two unconditional bounds

* **Every dimension.** The least full projector denominator $D(Y)$ satisfies [a polynomial bound](docs/PROJECTOR-HEIGHT.md) $D(Y)\le C(V)H(Y)^{9r^2}$, with $r$ the lattice rank and $H(Y)$ the intrinsic tensor height. Conversely, $H(Y)\le C^{\prime}(V)D(Y)^{6n^2}$ for $n$ the dimension of the largest prescribed tensor format. For each fixed $N$ there are only finitely many special subvarieties with $D(Y)\le N$. The same holds for relative optima in any fixed closed subset.
* **Curves.** Fix $\varepsilon>0$. Over an entire smooth model curve, the number of [points with a certificate of orbit loss at least two](docs/COUNTING.md) of denominator at most $N$ is $O_{V,\varepsilon}(N^\varepsilon)$. With a proper period map at a fixed domain level containing monodromy, [all atypical subvarieties](ZilberPink/BoundaryCount/Images.lean) obey this estimate by full projector denominator or intrinsic tensor height. The constant may also depend on the level. These counts allow arbitrary complex parameters and fixed factors. They do not bound the heights of all atypical points.

[These subpower bounds extend to divisors](docs/SECTIONS.md#counting-divisors) in every base dimension, at loss at least two or, for a proper period map at a domain level containing monodromy, under either atypicality test. They count distinct divisors. The [proof](ZilberPink/Slicing/Sections.lean) uses finitely many fixed curves and one distinct point for each divisor.

## Unconditional instances

A [test using three quadratic peripheral returns](docs/MONODROMY.md#quadratic-peripheral-monodromy) reduces to small monodromy in arbitrary rank. **On the original punctured line at neat levels it forces a constant period map and rules out properness.** The dimension bound also applies on regular pullbacks, where the level can differ.

For **any finite sum of elliptic variations on a punctured complex line**, [`BKU.elliptic_line`](ZilberPink/RationalCurves/Line.lean) proves finiteness of its maximal atypical subvarieties and that they do not cover the base, using both tests in [the statement above](#the-statement). The level must be arithmetic and the period map proper. The numerical exceptional set is finite even without those two premises. The punctures may be transcendental and the sum may have fixed parts. [Proof and parameter theorem](docs/RATIONAL-CURVES.md).

The [higher-dimensional extension](ZilberPink/RationalCurves/RankTwo.lean) applies to a base dominated by a regular map from an affine principal open, when the joint period dimension is at most one. Fix a common weight. Every summand of positive period dimension must have rank at most two. Summands of period dimension zero may have arbitrary rank. At a proper arithmetic level the two atypicality tests give finitely many maximal members. Individual exceptional fibers may have positive dimension.

For a **single integral variation of arbitrary rank and pure weight**, [`BKU.neat_ternary_ideals`](ZilberPink/RationalCurves/Ideals.lean) gives both proper-map conclusions on a punctured line at the precise levels of `BKU.Conjecture`. The extra restriction on the variation is that every simple complex ideal of the moving Lie algebra be rational and three-dimensional. On the higher-dimensional bases just described, `BKU.ternary_period_curve` gives the same conclusion. In both cases a possibly non-neat arithmetic level is allowed if monodromy is neat or generated by unipotents. No splitting of the original lattice is required. [Hypotheses and proof](docs/RATIONAL-CURVES.md#variations-of-arbitrary-rank).

For a **finite sum of systems in one pure weight**, [`BKU.small_domains_line` and `BKU.small_domains_period_curve`](ZilberPink/RationalCurves/SmallDomains.lean) give the same conclusion if the [orbit dimension contributed by monodromy](docs/RATIONAL-CURVES.md#sums-with-one-dimensional-moving-domains) is at most one in each moving summand. The joint monodromy group must be neat or generated by unipotents. No test on rational ideals is required.

At a connected neat integral level containing monodromy, with a proper period map, [the atypical family is empty](docs/MOVING-PERIODS.md#when-the-periods-fill-the-moving-orbit) if the period dimension equals the dimension of the moving monodromy orbit. Arbitrary stationary factors and critical points are allowed.

[Lean proves emptiness](ZilberPink/BKUAlgebraicCases.lean) in rank at most three, in period dimension zero or in generic domain dimension at most one. It proves [finiteness](ZilberPink/BKUCases.lean) when the period dimension is the full generic domain dimension. That last statement allows singularities of the quotient. In lattice rank at most two it also [constructs an algebraic model](ZilberPink/BBTIndexRankTwo.lean) at every admissible arithmetic level. Neither a proper map nor a supplied period factor is required in this last result.

[A rank-twelve example](docs/ARITHMETIC.md#two-counterexamples) has finitely many complex optima on each closed input and satisfies the analytic conclusion after every regular pullback. It nevertheless has a nonarithmetic optimal singleton where the interior jet inequality fails in every arithmetic chart. The [proof of finiteness](ZilberPink/BKUFrozenTriple.lean) uses the modular triple criterion on curves with two unrestricted parameters and any number of constant transcendental ones.

[Dominant correspondences](docs/CORRESPONDENCES.md) give finiteness on certain products of period curves. More generally, consider two variations of the same weight pulled back to an arbitrary smooth base from punctured complex lines. At a proper period level, [Lean proves](ZilberPink/BKUProjected.lean) finiteness of the globally maximal atypical members that project densely to **each** line. The two maps need not be independent. The file gives a version for longer lists with explicit monodromy and orbit-dimension conditions. Subvarieties constant over a line, including isolated points, are outside this finiteness assertion.

On a stable base, [every special subvariety is defined over the algebraic numbers when the generic period dimension equals the generic Hodge domain dimension](ZilberPink/CMFilling.lean). The statement allows critical points and arbitrary fiber dimension. [The proof](docs/TORI.md#full-period-dimension-in-arbitrary-rank) uses rational translates and dominant correspondences on the square. [The same descent result](ZilberPink/BKUFillingSources.lean) applies to finite sums of one weight locally represented by equivariant pullbacks from such sources, even if the joint map has smaller rank.

[Lean proves a sharper criterion over rational principal opens](ZilberPink/BKUNonfilling.lean). Only residual losses that involve a factor without such a source still require a denominator estimate. The separate uniform estimate at algebraic points remains open. Descent of all special subvarieties would not by itself prove finiteness.

For [modular invariants rational in a common parameter](docs/RATIONAL-CURVES.md), Lean proves [proper-map finiteness and the uniform projector bound](ZilberPink/RationalCurves/Finiteness.lean) under the stated orbit-rank identification. The coefficients may be complex. The functions can be repeated or constant. An [elementary parameter statement](ZilberPink/RationalCurves/Parameters.lean) gives finiteness for two modular conditions on nonconstant, pairwise Hecke-independent functions. Independently, with [at most two moving invariants](ZilberPink/CommonPole/Fixed.lean), finiteness holds on any irreducible curve with regular Legendre parameters.

For general curves in products of Legendre parameter lines, [the remaining equivalent tests](ZilberPink/PlaneCurves/Remaining.lean) involve ordinary matches in a triple or two disjoint pairs. The relevant projections admit no rational parametrization even after taking image closure. Each satisfies an irreducible equation of equal separate degrees $d\ge2$ and total degree greater than $d$. Both tests remain open here.

[On unirational bases](docs/SECTIONS.md#finiteness-without-a-cutoff), the rank-two, ternary and small-domain cases above give finiteness of all atypical divisors with no period dimension bound. In period dimension two, this proves finiteness for **every** positive-period atypical member. It leaves precisely a height bound for the maximal period-zero members of source codimension two.

A [separate projection bound](docs/ISOLATION.md#period-dimension-two) controls the period-zero maximal members in period dimension two when the individual high levels and certain pairs have period dimension at most one and the remaining part passes a finiteness or period test.

### Further cases in small dimension

Lean proves [finiteness for a moving orbit of dimension at most two](docs/DENOMINATORS.md#moving-orbit-dimension-at-most-two) with an elliptic comparison and arbitrary fixed part.

The [denominator estimate for split ternary fibers](docs/DENOMINATORS.md) depends on the complexity of the arithmetic input. For [reciprocal projections of modular triples](docs/DENOMINATORS.md#reciprocal-projections-in-three-coordinates), Lean proves finiteness on a complex curve without a height cutoff.

The [one boundary point theorem](docs/DENOMINATORS.md#one-boundary-point-of-a-curve-in-a-legendre-product) proves finiteness for complex modular triples with a suitable limit. The two finite invariants may approach the same CM value. [The corresponding variation theorem](docs/DENOMINATORS.md#variations-on-higher-dimensional-bases) allows an arbitrary fixed part when the moving adjoint has an elliptic comparison of period dimension at most one passing a boundary or height test on each required projection.

For [rational three-dimensional monodromy ideals](docs/TERNARY.md) Lean proves descent up to finitely many atypical members on arithmetic bases of period dimension at most one. Finiteness of all relative optima in this setting is equivalent to a polynomial bound for algebraic points of the three-punctured sphere. On that sphere the bound [holds for loop-invariant ideals with rational null vectors](docs/TERNARY.md#a-proved-case-on-the-three-punctured-sphere). The universal bound remains open. On products of two smooth curves an [independent theorem](docs/CORRESPONDENCES.md) counts all atypical correspondences dominant over both curves for external sums, with no restrictions on the monodromy ideals.

## Results for the arithmetic route

The [arithmetic transport bounds](docs/ARITHMETIC-JETS.md) control both the finite operators and their inverses at every place. On a fixed marked arithmetic punctured line, Lean proves which residue is read at each oriented embedding. Comparing two packets of readings as in Lemma 2.2 remains open.

The [frozen-pair bounds](docs/MOVING-PERIODS.md#which-frozen-pairs-still-need-arithmetic-comparison) compare projector denominators for very general anchors and for certain prescribed partners. Isolated relations between two fibers of maximal individual rank still present an obstruction.

On a principal affine open, [comparison of the moving Lie bracket and Hodge jets](docs/SECTIONS.md#local-filtered-lie-connections) is equivalent to one arithmetic filtered Lie frame at one center. With zero flat ideal, this is also equivalent to [a presentation on a finite Zariski cover](docs/SECTIONS.md#from-one-germ-to-a-finite-zariski-cover). Existence is unconditional for an algebraic principal open when the monodromy Lie dimension is at most five or each complex simple ideal is rational of dimension three. A single number field suffices for comparison on fibers at conjugate points. With zero flat ideal, [regular singularity holds on every meromorphic arc](docs/SECTIONS.md#regular-singularity-along-meromorphic-arcs) through the base or tending to its boundary. A compatible global logarithmic extension is not constructed. The [Betti rationality test](docs/SECTIONS.md#what-is-needed-in-the-betti-marking) remains open in general. Under this test on curves and the stated availability of conjugate parameter values, relative finiteness is equivalent to a polynomial bound for the least certificate denominator in the degree of the parameter tuple.

On a principal affine open over the algebraic numbers, [projector regularity](docs/FIELD.md#projectors-at-arbitrary-centers) holds on the germ of the arithmetic envelope at every complex point for sums of moving weight-zero rank-three systems and for moving adjoints with individually invariant rational ternary simple ideals. This concerns a chosen local frame. It gives no uniform bound on the rational projector in the integral marking. In arbitrary rank the [criterion on a single curve](docs/SECTIONS.md#comparing-the-jets-at-different-points) specifies when unfiltered descent on the curve is equivalent to comparison of the moving bracket and filtration derivatives across the base.

[A single pointed curve](docs/SECTIONS.md#curves-through-a-prescribed-point) preserves the marked generic Mumford–Tate group and the monodromy Lie algebra for all integral variations up to a prescribed rank. On affine principal opens the curve can be a polynomial arc, with its exponents chosen from degree, dimension and rank bounds. At an algebraic center of an algebraic principal open, [algebraicity of the normalized flag jets](docs/SECTIONS.md#what-the-jets-say-about-descent) holds in rank at most three. The initial change of basis can be transcendental.

The [elliptic field estimate](docs/ELLIPTIC.md) is unconditional. For algebraic Legendre parameters $x,y$ in a number field $K$, the least positive determinant of a match, when one exists, is polynomially bounded in $[K:\mathbb Q](2+h(x)+h(y))$. This suffices for height comparison on every fixed power of an integral elliptic sum over a stable model. It supplies no bound independent of the point. Even with $x=3$, every positive match index occurs as $y$ ranges over algebraic parameters.

For elliptic sums on smooth complex model curves, [the count and transfer argument prove finiteness](ZilberPink/ModularCurves/ComplexHeight.lean) of the numerical exceptions of absolute logarithmic projective height at most $C d^k$ for fixed $C,k$. Here $d$ is the degree of the field of homogeneous coordinate ratios. There is no such proof here for all **algebraic** numerical exceptions on an arbitrary curve. The cutoff test alone says nothing about transcendental exceptions.

[Comparison at one generic fiber](docs/GENERIC.md) has a different scope. It can transfer finiteness from a full-period system on a complex base, and gives descent bounds over stable bases. A test on the joint Mumford–Tate orbit at a single pair of points replaces comparison along every germ. The [horizontality obstruction](ZilberPink/OrbitComparisonHorizontal.lean) excludes this method if the generic adjoint Hodge structure has a nonzero component of degree below $-1$.

## Inspect the actual types

[Build only the statement, inspect the main implications or run the full checks](README.md#run-the-checks). [CheckBKU.lean](CheckBKU.lean) prints the essential definitions and hypotheses. The comparison papers contribute no Lean axioms.
