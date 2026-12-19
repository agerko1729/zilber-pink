# Affine equations for the two period comparisons

This guide describes the deductions from the arithmetic comparison used in [§8 of the manuscript](../main.tex). The cited source for that input is [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, Theorem 7.6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2862). For the ensuing finiteness implication and the distinction between the auxiliary arithmetic model and a complex pullback, see [the comparison guide](COMPARISON.md).

## Lie inclusion at an ordinary point

[`ordinaryLieAt_center`](ZilberPink/ZOComparison.lean) gives the conclusion of the ordinary rank lemma in §8.1 on an arithmetic patch, assuming the low comparison and the marked descent input. Write $p=(x,c(x))$ in normalized chart coordinates, $N$ for its algebraic-number relation locus, $Y$ for that of $x$, and $\Psi(y,\sigma)=c(y)^{-1}\sigma$. The conclusion is

$$\operatorname{Lie}(M_Y)_{\mathbb C}\ \subseteq\ d\Psi_p(T_pN).$$

The [group of the base germ](ZilberPink/ZOGermGroup.lean) is formed in the patch marking. It is attained on $Y$ and, for smooth ambient models, has the generic group and orbit dimensions. The [tangent space](ZilberPink/ZOTangent.lean) is the joint kernel of the differentials of **all** polynomial relations with algebraic coefficients at $p$.

[`LowComparisonAt`](ZilberPink/ZOPatch.lean) asks for a negligibly displaced point **on the comparison graph** with gap and the full Lie inclusion on its low tangent space. Neither point is required to have algebraic coordinates or algebraic periods. The original tuple needs no gap. Fixed relations [specialize](ZilberPink/ZOSpecializes.lean), the displaced germ [factors through the ordinary chart](ZilberPink/ZOFactor.lean), and its base component admits a [two-sided immersed plot](ZilberPink/ZOLocal.lean). This gives [ordinary representatives in the identity fiber](ZilberPink/ZOOrdinary.lean). Constancy of the differential image there and density of algebraic **base** points give the approximants for [marked Lie descent](ZilberPink/ZOInclusion.lean). Closed tensor orbits or the local bounded sheet alternative suffice for this last step.

For arithmetic descent of an optimum, it suffices to bound the dimension of $d\Psi_p(T_pN)$ modulo the flag stabilizer **from below** by the generic orbit dimension of $Y$. [`optimum_defined_of_comparisonRank`](ZilberPink/ZOTest.lean) uses this test at centers on the source which are generic for its arithmetic envelope. This route needs no displaced representative or tensor locus hypothesis. The rank bound remains a period comparison to prove. Neither route proves the arithmetic comparison of EZP Theorem 7.6(ii) for path-geometric lists.

## From low tests to a smooth germ

The main result for §8.2 is [`AffineInput.precision`](ZilberPink/ZLInput.lean). It constructs the comparison on an arithmetic enlargement of the sampled subvariety.

Fix an ultrafilter on the natural numbers and an integer scale $u$ tending to infinity along it. [`LowHeight`](ZilberPink/LowHeight.lean) bounds the polynomial degree, coefficient field degree and individual affine logarithmic heights by subpower functions of $u$. A subpower cost is eventually at most $u^\epsilon$ for each fixed $\epsilon>0$. Fields may vary with the index. A [finite list of low tests](ZilberPink/ZLTests.lean) has a common subpower budget even if its length grows. For a fixed number of tests in a fixed number of coordinates Lean also constructs a [common number field and denominator](ZilberPink/ZLClear.lean).

For any sequence of affine tuples choose a [maximum number of independent vanishing rows](ZilberPink/ZLMax.lean) in a square polynomial coordinate map with invertible Jacobian. This gives an [immersed holomorphic chart](ZilberPink/ZLImplicit.lean) for the germ cut out by those rows. [`MaximalSystem.exactLocus`](ZilberPink/ZLExact.lean) proves the quantifiers

$$\forall\text{ low sequences }q,\quad
\big( q_i(x_i)=0\text{ eventually} \big)\implies
\big( q_i\text{ vanishes on the chart germ eventually} \big).$$

The charts are chosen once. The exceptional indices may depend on $q$. This theorem about exact zeros requires no gap or growth bound on the tuples.

The [ideal of the chart germ](ZilberPink/ZOPrime.lean) is prime. It defines the unique irreducible component of the selected equations through the center and has the indicated Jacobian kernel as its full Zariski tangent space. Moderate representatives with gap and equal residue give [equal primes eventually](ZilberPink/ZOResidue.lean). Coordinate projection gives inclusion in the smaller tuple's locus. The theorem does not establish dominance.

The proof uses the [adjugate columns](ZilberPink/ZLJacobian.lean) for the free coordinates as polynomial tangent fields. If some iterated derivative is nonzero at the center, there is a [short word in the fields](ZilberPink/ZLWords.lean) with this property. For $n$ variables and degree bound $D$ its length is at most $k_{n+1}$, where $k_0=0$ and

$$k_{j+1}=k_j+\big((k_j+1)D+2\big)^{4^n}.$$

The bound uses the radical power estimate and prime height. Commutation of the fields is unnecessary. The preceding zero in this word is [still a low polynomial](ZilberPink/ZLWordHeight.lean). Its next derivative replaces a free Jacobian row by an independent vanishing row, contradicting maximality. Vanishing of all words gives vanishing on the [analytic germ](ZilberPink/ZLFlow.lean).

## The arithmetic component and the displaced point

[`BaseSamples`](ZilberPink/ZLBase.lean) requires that every low test with negligible value at the normalized base samples vanish identically on the sampled subvariety in that chart, eventually. This gives a gap on the base. A component $Y_i$ of the selected equations contains $Z_i$. With a model stable over the algebraic numbers, $Y_i$ is arithmetic and has subpower [chart cost](ZilberPink/ZLCost.lean). It [stays in the arithmetic input](ZilberPink/ZLInside.lean). For a low test, negligible value at the base sample is equivalent to eventual membership in the chart ideal of $Y_i$.

The [cost](ZilberPink/ZLCut.lean) minimizes the test budget for a presentation as an irreducible component on a standard affine chart meeting that component. The closed set used for the presentation includes the complement of the chart. There are only finitely many arithmetic subvarieties of bounded cost. The resulting monotone bound on global polynomial description height is non-effective. It does not prove a polynomial bound on Chow heights.

Two arguments keep the lifted germ on this particular component.

1. [Arithmetic ambient equations](ZilberPink/ZLAmbient.lean) put the implicit germ in the model. [Separators for the other components](ZilberPink/ZLComponent.lean) and classical density of relative Zariski opens put it in $Y_i$.
2. At moderate samples with a gap, the derivative of the [normalized coordinate map](ZilberPink/ZLNormalize.lean) stays uniformly close to the identity on a ball of radius 32 times the negligible displacement. An [inverse on a smaller ball](ZilberPink/ZLBall.lean) and the identity theorem [continue every polynomial equation](ZilberPink/ZLBridge.lean) valid on the first germ, including equations of arbitrarily large height. With a gap on the lifted tuple, [coordinate projection](ZilberPink/ZLProject.lean) and recovery of actual base points [put the lifted germ in $Y_i$](ZilberPink/ZLLands.lean).

[`BaseLocus.eq_of_residue`](ZilberPink/ZOUnique.lean) gives eventual equality of the base components, even when the samples come from different subvarieties. Thus the [Lie inclusion on the affine prime](ZilberPink/ZOComparisonPrime.lean) at the displaced graph center supplies the [precision lifts](ZilberPink/ZOLifts.lean) for the component through the original sample on a smooth stable model.

## From a frame chart to finiteness

[`precisionInput_of_affine`](ZilberPink/ZLPrecision.lean) combines the restricted [frame chart](ZilberPink/ZLFrame.lean), [Jacobian and horizontal rows](ZilberPink/ZLRows.lean), and bounded flag tests. [`AffineInput`](ZilberPink/ZLInput.lean) specializes this to the base component above. In a fixed [arithmetic patch](ZilberPink/ZLPatch.lean), the base recovery condition holds near the center. The [covariant derivative](ZilberPink/ZLConnection.lean) gives the horizontal kernel condition. [Clearing the connection denominators](ZilberPink/ZLOmega.lean) gives [one fixed low matrix](ZilberPink/ZLHorizontal.lean) annihilating velocities of the packed horizontal graph and supplying the kernel test at nearby representatives there, when the implicit projection agrees with the base coordinates.

There are two ways to state the remaining size obligation.

- [`optimalGraphEstimates_of_affine`](ZilberPink/ZLFiniteness.lean) uses the chart cost, the ordinary comparison, affine inputs at growing costs and the second subpower implication for a size function on subvarieties.
- [`finite_of_affine_basis`](ZilberPink/ZLMarked.lean) starts from arithmetic descent of the optima and uses the actual [Hodge basis heights](ZilberPink/PointBasisHeight.lean) of the polarized reference frames in the affine inputs. These frames can depend on the sequence. Optimality first gives $Z_i=Y_i$ eventually, hence a presentation of $Z_i$ by at most $n$ low equations in $n$ coordinates. Only for sequences with such a presentation is the subpower estimate on the reference heights required.

The construction still needs simultaneous base separation and graph sampling with moderate independent projected velocities, a negligibly displaced representative with a gap, and enough Lie directions modulo the flag stabilizer. It also needs the reference flags and rank bound, a fixed integral polynomial expression for the relative frame on the germ, and the marked size estimate. Local regularity of the de Rham data alone does not supply these arithmetic comparisons. The theorems do not establish them for arbitrary pullbacks, joint powers or path-geometric realizations.
