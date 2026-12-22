# What would finish the Lean proof?

**The project has no unconditional proof of the general conjecture.** It has an [exact statement](ZilberPink/BKUStatement.lean), a [proved equivalence](ZilberPink/BKUMain.lean) with one open estimate and [unconditional special cases](ZilberPink/BKUCases.lean). An unconditional proof would give a Lean term of type `ZilberPink.Coordinates.BKU.Conjecture` with no extra mathematical premises.

## The statement

The source is [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4), with their [proper period map convention](https://arxiv.org/pdf/2107.08838#page=3). The formal statement uses a single pure weight, a [sheaf of integral lattices](docs/SHEAVES.md), a polarization and a holomorphic horizontal filtration on a smooth irreducible complex quasi-projective [coordinate model](ZilberPink/SPModelObj.lean).

Let $S$ be the base, $Z$ a [special subvariety](ZilberPink/ImageConclusion.lean) and $\Phi$ the period map at the chosen level. Write $a,b$ for the dimensions of the generic Hodge domains on $S,Z$ and $p,q$ for the dimensions of $\Phi(S),\Phi(Z)$. The numerical test is

$$
a-q < (a-p)+(a-b).
$$

There is no positivity condition on $q$. A special $Z$ also qualifies if **all** of $\Phi(Z)$ lies in the singular locus of $\Phi(S)$. Both tests use the same quotient. The conclusion is finiteness of the maximal qualifying subvarieties under inclusion. It allows smaller ones to be infinite in number.

[Specialness](ZilberPink/BKUSpecialClosure.lean) has two equivalent descriptions at the indicated level. Parallel transport compares the generic group with that of every strict enlargement of $Z$. Equivalently, $Z$ must be an irreducible component of the preimage of the smallest projected Hodge subdomain containing $\Phi(Z)$. This preimage is Zariski closed. The projected subdomain is independent of the generic point and the path used to place its group and orbit. See [BKU, Definition 4.4 and Lemma 4.7](https://arxiv.org/pdf/2107.08838#page=15), which refer to Klingler and Otwinowska, Corollary 4.14. The [combined membership test](ZilberPink/BKUMembership.lean) expresses both atypicality clauses using this component condition.

[Lean proves](ZilberPink/BKUImages.lean) that on a proper map the actual images are closed, the indicated dimensions exist and are unique, and the family agrees with the one computed from regular germs of the reduced period spaces. For any such family the [maximal members](ZilberPink/ClosedAtypicalComponents.lean) are exactly the maximal irreducible closed subvarieties of its union. The union [cannot equal the base](ZilberPink/ClosedAtypicalAnalytic.lean). The missing assertion is that the union is Zariski closed.

## The open estimate

In the namespace `ZilberPink.Coordinates` the proved equivalence reads

```lean
BKU.conjecture_iff_projectors :
  BKU.Conjecture ↔ PairProjector.ComplexEstimate
```

Fix a principal open of complex affine space of dimension $d>0$ and a list of at most $2(d+1)$ of the specified irreducible moving systems. At a point where the orbit dimension of their sum drops by more than $d$, **some pair** of list members must admit a rational Lie subalgebra certifying a strict drop. One integer bound must work for the denominators of the corresponding orthogonal projectors at **every** such point. The list has no repetitions. The certifying pair can use the same member twice, and both the pair and the subalgebra can vary with the point. [Exact estimate and proof of the reduction](docs/FACTORS.md).

[A sharper equivalent test](docs/COUNTING.md#a-smaller-test-for-the-open-projector-bound) further restricts list sizes. At size $2(d+1)$, it suffices to treat points where every subset of factors loses exactly one dimension per intact pair of a single perfect matching.

The strict inequality matters. [Lean gives a counterexample](ZilberPink/BKUSharp.lean) on a one-dimensional principal open, with at most two distinct irreducible moving factors and generic orbit dimension two. A uniform denominator bound exists at losses of two but fails if loss one is admitted. In the [reciprocal Legendre pair](ZilberPink/BKUBorderline.lean) the points of loss exactly one are Zariski dense. A uniform bound on even one certifying pair per point would contradict this density.

The [arithmetic route](docs/ARITHMETIC.md) separates estimates at algebraic points from the [residual comparison](docs/JOINT.md) and the passage to complex parameters. The route closest to the manuscript takes moving realizations and finiteness on powers. These premises are unproved in general. Lean [refutes an older unrestricted hypothesis](ZilberPink/BKUPowerObstruction.lean). The [guide by topic](docs/README.md) traces the separate comparisons to the [manuscript review](../REVIEW.md).

## Three choices of scope

| Formulation | What Lean proves equivalent to it |
| --- | --- |
| [Proper period maps](ZilberPink/BKUStatement.lean) at neat finite-index integral levels in the real identity component | The open projector estimate |
| [Reduced analytic period closures](ZilberPink/AnalyticZilberPink.lean) at arbitrary admissible arithmetic levels | The same estimate |
| [Existence of dominant algebraic period models and finiteness](ZilberPink/ZilberPinkStatement.lean) | The same estimate and existence of the models at the stated levels |

The first equivalence uses [closed embeddings at connected neat levels](ZilberPink/BKUEmbedded.lean) to prove the reverse implication. No general construction of a compactification is needed for the equivalence. At a **fixed** level a [supplied dominant algebraic period model](ZilberPink/ZilberPinkLevel.lean) gives exactly the same atypical family as the analytic one. Singularities need not be preserved on changing levels.

[Existence of models](ZilberPink/GenericLevelImages.lean) is an additional assertion modeled on [Bakker, Brunebarbe and Tsimerman, Theorem 1.1](https://arxiv.org/pdf/1811.12230#page=1). We distinguish levels inside the generic group from domain-preserving arithmetic extensions. [A level of the first kind exists](ZilberPink/ZilberPinkAllLevels.lean) on the original base precisely when its monodromy lies inside the generic group. There is always a level of the second kind. [Some explicit model constructions](docs/MODULAR.md) are unconditional.

The translation uses projective charts and analytic filtrations. It does not give a general equivalence with arbitrary scheme presentations, construct a regular algebraic filtered connection on every input, or treat mixed variations or arbitrary sums across weights. The [scope of the comparison](docs/SHEAVES.md#scope-of-the-level-comparison) and the [input definitions](README.md#statement-and-hypotheses) are part of the mathematical audit.

## Two unconditional bounds

* **Every dimension.** The least full projector denominator $D(Y)$ satisfies [a polynomial bound](docs/PROJECTOR-HEIGHT.md) $D(Y)\le C(V)H(Y)^{9r^2}$, with $r$ the lattice rank and $H(Y)$ the intrinsic tensor height. Conversely, $H(Y)\le C^{\prime}(V)D(Y)^{6n^2}$ for $n$ the dimension of the largest prescribed tensor format. For each fixed $N$ there are only finitely many special subvarieties with $D(Y)\le N$. The same holds for relative optima in any fixed closed subset.
* **Curves.** Fix $\varepsilon>0$. Over an entire smooth model curve, the number of [points with a certificate of orbit loss at least two](docs/COUNTING.md) of denominator at most $N$ is $O_{V,\varepsilon}(N^\varepsilon)$. With a proper period map at a fixed domain level containing monodromy, [all atypical subvarieties](ZilberPink/BoundaryCount/Images.lean) obey this estimate by full projector denominator or intrinsic tensor height. The constant may also depend on the level. These counts allow arbitrary complex parameters and fixed factors. They do not bound the heights of all atypical points.

## Unconditional instances

[Lean proves emptiness](ZilberPink/BKUAlgebraicCases.lean) in rank at most three, in period dimension zero or in generic domain dimension at most one. It proves [finiteness](ZilberPink/BKUCases.lean) when the period dimension is the full generic domain dimension. That last statement allows singularities of the quotient. In lattice rank at most two it also [constructs an algebraic model](ZilberPink/BBTIndexRankTwo.lean) at every admissible arithmetic level. Neither a proper map nor a supplied period factor is required in this last result.

[A rank-twelve example](docs/ARITHMETIC.md#two-counterexamples) has finitely many complex optima on each closed input and satisfies the analytic conclusion after every regular pullback. It nevertheless has a nonarithmetic optimal singleton where the interior jet inequality fails in every arithmetic chart. The [proof of finiteness](ZilberPink/BKUFrozenTriple.lean) uses the modular triple criterion on curves with two unrestricted parameters and any number of constant transcendental ones.

[Dominant correspondences](docs/CORRESPONDENCES.md) give finiteness on certain products of period curves. More generally, consider two variations of the same weight pulled back to an arbitrary smooth base from punctured complex lines. At a proper period level, [Lean proves](ZilberPink/BKUProjected.lean) finiteness of the globally maximal atypical members that project densely to **each** line. The two maps need not be independent. The file gives a version for longer lists with explicit monodromy and orbit-dimension conditions. Subvarieties constant over a line, including isolated points, are outside this finiteness assertion.

On a stable base, [every special subvariety is defined over the algebraic numbers when the generic period dimension equals the generic Hodge domain dimension](ZilberPink/CMFilling.lean). The statement allows critical points and arbitrary fiber dimension. [The proof](docs/TORI.md#full-period-dimension-in-arbitrary-rank) uses rational translates and dominant correspondences on the square. [The same descent result](ZilberPink/BKUFillingSources.lean) applies to finite sums of one weight locally represented by equivariant pullbacks from such sources, even if the joint map has smaller rank.

[Lean proves a sharper criterion over rational principal opens](ZilberPink/BKUNonfilling.lean). Only residual losses that involve a factor without such a source still require a denominator estimate. The separate uniform estimate at algebraic points remains open. Descent of all special subvarieties would not by itself prove finiteness.

For [elliptic sums with polynomial invariants](docs/COMMON-POLE.md), the [proper-map conclusion and uniform projector estimate](ZilberPink/CommonPole/Conclusion.lean) hold. The varying coordinates can be monic rational polynomials of arbitrary positive degrees in one parameter. [Arbitrary constant coordinates](ZilberPink/CommonPole/Fixed.lean) can be adjoined. With regular Legendre parameters on an irreducible curve, finiteness also holds when at most two invariants vary, without a polynomial assumption. These cases require no conjecture on curves in modular powers.

## Results for the arithmetic route

The [elliptic field estimate](docs/ELLIPTIC.md) is unconditional. For algebraic Legendre parameters $x,y$ in a number field $K$, the least positive determinant of a match, when one exists, is polynomially bounded in $[K:\mathbb Q](2+h(x)+h(y))$. This suffices for height comparison on every fixed power of an integral elliptic sum over a stable model. It supplies no bound independent of the point. Even with $x=3$, every positive match index occurs as $y$ ranges over algebraic parameters.

For elliptic sums on smooth model curves stable over $\overline{\mathbb Q}$, [the count proves finiteness](docs/COUNTING.md#elliptic-sums-on-curves) of the numerical exceptions of absolute logarithmic projective height at most $C d^k$ for fixed $C,k$. Here $d$ is the degree of the field of homogeneous coordinate ratios. Even a polynomial bound of this kind on the **entire** numerical locus is open in general.

[Comparison at one generic fiber](docs/GENERIC.md) has a different scope. It can transfer finiteness from a full-period system on a complex base, and gives descent bounds over stable bases. A test on the joint Mumford–Tate orbit at a single pair of points replaces comparison along every germ. The [horizontality obstruction](ZilberPink/OrbitComparisonHorizontal.lean) excludes this method if the generic adjoint Hodge structure has a nonzero component of degree below $-1$.

## Inspect the actual types

[Build only the statement, inspect the main implications or run the full checks](README.md#run-the-checks). [CheckBKU.lean](CheckBKU.lean) prints the essential definitions and hypotheses. The comparison papers contribute no Lean axioms.
