# What would finish the Lean proof?

**The project has no unconditional proof of the general conjecture.** It has an [exact statement](ZilberPink/BKUStatement.lean), a [proved equivalence](ZilberPink/BKUMain.lean) with one open estimate and [unconditional special cases](ZilberPink/BKUCases.lean). An unconditional proof would give a Lean term of type `ZilberPink.Coordinates.BKU.Conjecture` with no extra mathematical premises.

## The statement

The source is [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4), with their [proper period map convention](https://arxiv.org/pdf/2107.08838#page=3). The formal statement uses a single pure weight, a [sheaf of integral lattices](SHEAVES.md), a polarization and a holomorphic horizontal filtration on a smooth irreducible complex quasi-projective [coordinate model](ZilberPink/SPModelObj.lean).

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

Fix a principal open of complex affine space of dimension $d>0$ and a list of at most $2(d+1)$ of the specified irreducible moving systems. At a point where the orbit dimension of their sum drops by more than $d$, **some pair** of list members must admit a rational Lie subalgebra certifying a strict drop. One integer bound must work for the denominators of the corresponding orthogonal projectors at **every** such point. The list has no repetitions. The certifying pair can use the same member twice, and both the pair and the subalgebra can vary with the point. [Exact estimate and proof of the reduction](FACTORS.md).

The strict inequality matters. [Lean gives a counterexample](ZilberPink/BKUSharp.lean) on a one-dimensional principal open, with at most two distinct irreducible moving factors and generic orbit dimension two. A uniform denominator bound exists at losses of two but fails if loss one is admitted. In the [reciprocal Legendre pair](ZilberPink/BKUBorderline.lean) the points of loss exactly one are Zariski dense. A uniform bound on even one certifying pair per point would contradict this density.

An alternative [arithmetic route](ZilberPink/BKUMain.lean) takes three premises concerning conjugate traces, algebraic points and arithmetic envelopes. The route closest to the manuscript takes [moving realizations and stable power finiteness](ZilberPink/BKURealizations.lean). **The previous comparison premise for all stable systems is false.** The [correction and two counterexamples](ARITHMETIC.md) explain why the scope of those estimates matters. The project does not derive these premises from the three comparison preprints. Their precise scope matters even when `#print axioms` reports only standard Lean axioms. See [the manuscript review](../REVIEW.md), [traces](TRACE.md), [energy](ENERGY.md), [filtered descent](DESCENT.md) and [the two graph comparisons](COMPARISON.md).

[A more explicit sufficient condition](ZilberPink/BKUArithmeticRoute.lean) separates ordinary conjugate traces from three tests on rational bases. One is a bound on small invariant tensors and the other two control jets. See the [deduction of the height bound](COMPARISON.md#the-height-input-in-one-tensor-representation) and a [checked obstruction to treating the source itself as a mixed Shimura tile](COMPARISON.md#limits-of-direct-transfer-from-the-mixed-shimura-formalization).

The [restricted criterion](ZilberPink/BKUBandRoute.lean) allows separate comparison systems for each required irreducible input. Its [extra arithmeticity requirements](ZilberPink/BKURelativeModels.lean) are explicit. A [horizontal summand of an arithmetic connection](CONNECTIONS.md) on a covering curve gives the trace condition. The [path estimate](SECTORS.md#marking-the-period-on-a-principal-affine-open) and a [coarse tensor bound](COMPARISON.md#precision-needed-to-distinguish-one-integral-hodge-tensor) are unconditional. The general existence of the summands and the finer estimates remain open.

[A test on the arithmetic envelope of one point](FIELD.md) separates a local theorem from two uniform estimates. Given an arithmetic patch, the point Lie projector detects an orbit drop in orders strictly below the fourth power of the rank. [Over rational bases](ZilberPink/BKUFieldExceptions.lean) the point problem is equivalent to the algebraic-point pair estimate together with a uniform denominator bound wherever a first-order test of arithmetic linear relations is unavailable. Neither estimate is proved in general.

[Descent in small Hodge domains](TORI.md) eliminates a whole class of systems from the residual estimate. For sums of one weight on stable bases, with each summand of generic domain dimension at most one or of period dimension zero, [Zilber–Pink after all regular pullbacks](ZilberPink/BKUSmallRoute.lean) is equivalent to an open nondensity test at algebraic points. Only loss exactly $d+1$ on arithmetic inputs of dimension $d$ is tested. The terms on the test side fill their individual domains, and the joint orbit dimension on the input equals the list length.

For arbitrary systems, [the monodromy bound](JOINT.md) identifies terms that can be deleted without changing the arithmetic envelope gain. A [one-power criterion](ZilberPink/BKUConstantGainCriterion.lean) gives finiteness on all complex closed inputs from arithmetic competitors and a strict bound on the gain. [The general conjecture implies](ZilberPink/BKUSmallRoute.lean) both the arithmetic point estimate and the residual estimate requiring a bound on a pair with at least one larger factor. Either integral conjugate traces or the remaining realizations would make the converse hold. These uniform estimates and the general passage to complex parameters remain open.

[Dominant correspondences](CORRESPONDENCES.md) give an unconditional geometric case. On the product of two punctured affine lines with separately pulled-back variations of equal weight, all atypical members dominant over both lines are finite in number. On any finite product the corresponding statement holds for divisors. The proof uses a single algebraic equation obtained by deforming analytic matches of filtrations on common summands. For the two-line surface [the full conclusion is equivalent to two remaining point estimates](ZilberPink/BKUBranchCriterion.lean).

[Contraction under arithmetic closure](ENVELOPES.md) is unconditional. On a stable base it gives exact descent criteria and a fiber inequality for optima. The [rational point problem](ZilberPink/BKUAnchorOneArity.lean) is equivalent to the algebraic-point estimate together with a bound on joint excess for tuples of optimal singletons. The bound is needed at just one positive arity per embedded weight-one system. A second [equivalent estimate](ZilberPink/BKUAnchorEstimate.lean) isolates the points that remain after accounting for arithmetic defect drops. These bounds are open.

## Three choices of scope

| Formulation | What Lean proves equivalent to it |
| --- | --- |
| [Proper period maps](ZilberPink/BKUStatement.lean) at neat finite-index integral levels in the real identity component | The open projector estimate |
| [Reduced analytic period closures](ZilberPink/AnalyticZilberPink.lean) at arbitrary admissible arithmetic levels | The same estimate |
| [Existence of dominant algebraic period models and finiteness](ZilberPink/ZilberPinkStatement.lean) | The same estimate and existence of the models at the stated levels |

The first equivalence uses [closed embeddings at connected neat levels](ZilberPink/BKUEmbedded.lean) to prove the reverse implication. No general construction of a compactification is needed for the equivalence. At a **fixed** level a [supplied dominant algebraic period model](ZilberPink/ZilberPinkLevel.lean) gives exactly the same atypical family as the analytic one. Singularities need not be preserved on changing levels.

[Existence of models](ZilberPink/GenericLevelImages.lean) is an additional assertion modeled on [Bakker, Brunebarbe and Tsimerman, Theorem 1.1](https://arxiv.org/pdf/1811.12230#page=1). We distinguish levels inside the generic group from domain-preserving arithmetic extensions. [A level of the first kind exists](ZilberPink/ZilberPinkAllLevels.lean) on the original base precisely when its monodromy lies inside the generic group. There is always a level of the second kind. [Some explicit model constructions](MODULAR.md) are unconditional.

The translation uses projective charts and analytic filtrations. It does not give a general equivalence with arbitrary scheme presentations, construct a regular algebraic filtered connection on every input, or treat mixed variations or arbitrary sums across weights. The [scope of the comparison](SHEAVES.md#scope-of-the-level-comparison) and the [input definitions](README.md#statement-and-hypotheses) are part of the mathematical audit.

## Unconditional instances

[Lean proves emptiness](ZilberPink/BKUAlgebraicCases.lean) in rank at most three, in period dimension zero or in generic domain dimension at most one. It proves [finiteness](ZilberPink/BKUCases.lean) when the period dimension is the full generic domain dimension. That last statement allows singularities of the quotient. In lattice rank at most two it also [constructs an algebraic model](ZilberPink/BBTIndexRankTwo.lean) at every admissible arithmetic level. Neither a proper map nor a supplied period factor is required in this last result.

[A rank-twelve example](ARITHMETIC.md#two-counterexamples) has finitely many complex optima on each closed input and satisfies the analytic conclusion after every regular pullback. It nevertheless has a nonarithmetic optimal singleton where the interior jet inequality fails in every arithmetic chart. The [proof of finiteness](ZilberPink/BKUFrozenTriple.lean) uses the modular triple criterion on curves with two unrestricted parameters and any number of constant transcendental ones.

## Inspect the actual types

From the repository root, with [elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
lake build ZilberPink.BKUAlgebraicCases ZilberPink.BKURelativeModels ZilberPink.BKUMembership ZilberPink.BKUSharp
lake build ZilberPink.BKUFieldExceptions ZilberPink.BKUFieldOptimumFrozen ZilberPink.BKUFieldPositiveIndex ZilberPink.BKUFieldTraceMatch
lake build ZilberPink.BKUAnchorEstimate ZilberPink.BKUAnchorFiberDimension ZilberPink.BKUAnchorFiberUniform ZilberPink.BKUAnchorOneArity
lake build ZilberPink.BKUAnchorOptimaTest ZilberPink.BKUAnchorPoint ZilberPink.BKUAnchorSimpleGroups ZilberPink.BKUAnchorStrata
lake build ZilberPink.BKUAnchorTupleOptimal ZilberPink.BKUAnchorCentralizer ZilberPink.BKUAnchorDefect
lake build ZilberPink.BKUConstantGainBound ZilberPink.BKUConstantGainExample ZilberPink.BKUConstantGainSites ZilberPink.BKUConstantGainSquare ZilberPink.BKUReturnFull ZilberPink.BKUReturnPointApplication ZilberPink.BKUSmallRoute
lake build ZilberPink.BKUBalanceOptimal ZilberPink.BKUBalancePeriod ZilberPink.BKUBalanceTernary ZilberPink.BKUBranchCriterion
lake build ZilberPink.BKUBranchProducts ZilberPink.BKUCrossDescent ZilberPink.BKUFiberBranchNecessary ZilberPink.BKUSupportRecenter
lake env lean -DwarningAsError=true CheckBKU.lean
```

[CheckBKU.lean](CheckBKU.lean) prints the definitions and the dependencies of key theorems. [The full check](README.md#run-the-checks) builds the entire library, audits every project declaration and replays safe, nonpartial declarations in a fresh kernel. The only accepted logical axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison papers contribute no axioms.
