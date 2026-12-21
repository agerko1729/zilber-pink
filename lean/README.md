# Lean formalization

**The general conjecture remains unproved in Lean.** The [formal statement](ZilberPink/BKUStatement.lean) uses the codimension inequality of Baldi, Klingler and Ullmo and their convention of a proper period map. The singularity clause tests the entire period image of each special subvariety.

[Lean proves an equivalence](ZilberPink/BKUMain.lean) with [one uniform denominator estimate](FACTORS.md) on pairs of irreducible moving systems. That estimate is open. The version also requiring a dominant algebraic period image at every level needs a separate existence theorem.

**[Arithmetic descent for small Hodge domains](TORI.md).** On any smooth stable model, every special subvariety descends to the algebraic numbers when the generic Hodge domain has dimension at most one. This extends to sums of one weight when each summand has period dimension equal to its generic Hodge domain dimension, at most one. For the class allowing additional period-zero terms, Zilber–Pink after all regular pullbacks is [equivalent to an open algebraic point test](ZilberPink/BKUSmallRoute.lean). [Which summands matter for descent](JOINT.md) explains the role of monodromy, a counterexample with a constant term and a sufficient finiteness criterion using one power.

**[Finiteness for dominant correspondences](CORRESPONDENCES.md).** For external sums on two punctured affine lines, Lean proves finiteness of all atypical subvarieties dominant over both factors. On arbitrary finite products it proves finiteness for atypical divisors dominant over every factor. Both results include singular period images. On the surface, two point estimates give an exact criterion for the remaining members.

[Arithmetic closure contracts differences of Hodge orbit dimensions](ENVELOPES.md). This unconditional theorem gives descent criteria and exact identities on powers. Assuming the algebraic-point estimate, a strict inequality on one power per system would settle the rational point problem. That inequality remains open.

[Orbit dimension on the arithmetic envelope of a point](FIELD.md) in a supplied arithmetic chart equals the minimum of the filtered ranks of projectors passing a finite derivative test. The minimum has no proved general bound on the size of a witness.

**[Read the theorem and its hypotheses](THEOREM.md)** · [Inspect the Lean types](CheckBKU.lean) · [Build and replay](README.md#run-the-checks) · [GitHub checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

**[Correction to the arithmetic proof route](ARITHMETIC.md)**. Lean refutes a former hypothesis requiring comparisons on every stable weight-zero system. The corrected route requires finiteness on powers, which passes from the moving part to the whole system. [Separate estimates on chosen systems](ZilberPink/BKURelativeModels.lean) and [arithmetic connections on covering curves](CONNECTIONS.md) give more precise sufficient conditions. Their general proofs are missing.

| Unconditional result | Scope |
| --- | --- |
| [Finiteness in the proper-map formulation](ZilberPink/BKUCases.lean) | Lattice rank at most three, constant periods, generic Hodge domain of dimension at most one, or full period dimension |
| [Finiteness with fixed factors](FACTORS.md#unconditional-finiteness-for-split-ternary-ideals) | Rational isotropic three-dimensional simple monodromy ideals and original generic orbit dimension at most two |
| [Algebraic period models](MODULAR.md) | Every admissible arithmetic level in rank at most two, with empty atypical locus. Explicit ordered modular squares are also treated |
| [Finiteness for elliptic pairs](ZilberPink/EllipticModularConclusion.lean) | Two elliptic systems on the same smooth complex base |
| [Finiteness in Legendre powers](MODULAR.md#allowing-constant-coordinates) | Maximal special members with at most two constant coordinates in any closed input |
| [Bounded Hodge height](HEIGHT.md#bounded-height-on-smooth-bases) | Optimal finiteness for each fixed height cutoff |

The [axiom audit](Audit.lean) checks every project declaration and allows only `propext`, `Classical.choice` and `Quot.sound`. The workflow also replays the safe, nonpartial declarations in the import closure in a fresh kernel. **An axiom audit does not discharge theorem hypotheses.**

This library uses complex projective coordinates, locally constant changes of integral lattice basis and polarized horizontal Hodge filtrations. OpenAI’s Codex was used to write and check the files.

<details>
<summary>Further results and equivalent open estimates</summary>

**[An equivalent estimate at one fiber](PROJECTORS.md)** asks for a single denominator bound per moving system. At every point a rational projector with that bound must certify an upper bound for the Hodge orbit dimension within the dimension of the base. Lean constructs exact projectors at every point. The uniform estimate allowing this error remains open.

[Finiteness of optima for curves in all Legendre powers](CM.md#two-disjoint-matches-on-a-surface) now reduces to two tests on algebraic points of curves defined over the algebraic numbers, in the third and fourth powers. Both tests are open in Lean.

**Unconditional results** include [arithmeticity of special subvarieties for moving factors of rank at most three on arithmetic affine principal opens](SPECTRA.md#arithmetic-special-subvarieties-in-small-moving-factors) and [ordinary trace integrality for rational three-dimensional monodromy ideals](SPECTRA.md#ordinary-conjugate-spectra-for-permuted-three-dimensional-ideals). With the indicated site or compactness hypotheses, the [denominator of the full Lie projector and Hodge height bound one another polynomially](PROJECTORS.md#comparing-the-denominator-with-hodge-height). A [test on $2(d+1)$ Legendre factors](POINTS.md#how-many-summands-suffice-for-finiteness) is equivalent to finiteness of optima for the pointwise elliptic systems of period rank at most $d$. That test remains open in general.

**[An open estimate on two fibers](POINTS.md#two-fibers-suffice-for-the-open-growth-tests)** is equivalent to the analytic conjecture. Take any of the specified moving weight-zero systems on a complex principal open $B$ of dimension $d$. In every Zariski dense subset of $B$, find $x,y$ satisfying

$$
a(x,y)-a(x)\ \ge\ a(B)-d.
$$

Here $a$ denotes the Hodge orbit dimension for the joint fiber, the first fiber, or the generic fiber of $B$, respectively. Lean proves [the equivalence](ZilberPink/ZilberPinkPairs.lean). The lower bound remains open. For the [algebraic formulation](ZilberPink/GenericLevelImages.lean) at levels inside the generic group one also needs algebraic period images. [A fixed summand can be handled](POINTS.md#a-single-square-for-eliminating-a-fixed-summand) by proving optimal finiteness on all closed inputs of the moving system’s square.

**[Unconditional case for elliptic pairs](CM.md#arbitrary-integral-elliptic-variations).** Lean proves [Zilber–Pink for the direct sum](ZilberPink/EllipticModularConclusion.lean) of any two polarized integral variations of elliptic type in the model, including all regular pullbacks and eligible arithmetic levels. The proof uses a correspondence with the [Legendre square](CM.md#finiteness-on-the-legendre-square) with finite fibers over the base, together with the formalized [André theorem](ZilberPink/AndreLegendre.lean) on pairs of CM points. Longer sums are covered when their generic orbit dimension is at most two. At orbit dimension at most three, [finiteness of optima](CM.md#every-nonarithmetic-input-in-the-legendre-cube) holds for every irreducible closed input in a Legendre power that is not defined over the algebraic numbers.

[Arithmetic descent](RIGIDITY.md#the-original-and-moving-connections) of the original connection on a line punctured at algebraic numbers is equivalent to joint descent of the moving connection, filtration and bracket. This holds for rank at most three, finite monodromy, and irreducible positive rigidity index. In rank two with positive period dimension the [original filtration also descends](RIGIDITY.md#arithmeticity-in-rank-two). [On the three-punctured sphere](RIGIDITY.md#simple-moving-factors-and-remaining-three-point-tests) the unproved connection tests reduce to finite lists of moving systems in rank six and ranks at least eight. A [centralizer test](ZilberPink/AdjointMeridianLie.lean) on any algebraically punctured line gives both arithmeticity of the connection and a finite Galois orbit of the dyadic character.

**[Three open premises](CERTIFICATES.md)** suffice for the [analytic conjecture](ZilberPink/ZilberPinkCertificates.lean). One is a [finite Jacobian rank test](MOTION.md#an-equivalent-first-order-test) for each normalized differential equation on a punctured line. The other two bound a single Hodge tensor at specified points of systems on rational affine opens. Lean proves the trace test [in every rank up to three](SPECTRA.md) for arbitrary complex punctures, and for higher-rank systems obtained as virtual tensor subquotients of systems that pass. It does not prove the two point bounds.

**[An open criterion in terms of traces](MOTION.md).** For any normalized equation of a variation on a punctured plane, conjugate the coefficients over the algebraic numbers. If the resulting ordinary monodromy has integer trace on every loop, for all such equations and conjugations, the analytic conjecture is equivalent to the open [rational point test](POINTS.md). Lean proves that this hypothesis is equivalent to passing the exceptional trace test and to the absence of universally exceptional configurations.

[Three tests for complex parameters](ISOLATION.md) use isolated punctures, local marking germs or ordinary loop traces. A [bound on monodromy centralizers](ZilberPink/PunctureAlignLie.lean) gives an unconditional arithmetic realization of moving monodromy on arbitrarily punctured lines. The general tests remain open.

[Global arithmetic realization](TUBES.md) holds for the moving monodromy of all integral fiber variations outside one meagre set in a smooth arithmetic family of punctured lines. In dimension one the set is countable. The [remaining complex matching test](ZilberPink/TubeExceptionalMatch.lean) asks only about punctures exceptional on every arithmetic envelope. At transcendence degree at most one, only countably many finite configurations can be exceptional. The matching and rational point tests are unproved.

**[An equivalent pair of open claims](TUBES.md#changing-the-coefficient-embedding).** Lean proves the analytic conjecture equivalent to the rational point test together with invariance of a universal orbit bound under conjugating the coefficients of the base equation. The [generic coefficient theorem](ZilberPink/StrataTubeConclusion.lean) gives one arithmetic comparison target on a nonempty Zariski open unconditionally for a residual set of coefficient parameters.

[Local families](LEAVES.md#a-local-variation-over-the-joint-level) on punctured lines have opposed, polarized Hodge filtrations near the center of the marked monodromy and polarization level. For the moving adjoint, Lean constructs an integral variation on the local total space. The [change of parameter](PATCHES.md) has two criteria, including one for one-dimensional arithmetic relation loci that uses no descent hypothesis. The general arithmetic orbit estimate and persistence at arbitrary complex parameters are unproved.

**[Two remaining tests](POINTS.md).** A [Lean theorem](ZilberPink/MatchingOneConclusion.lean) reduces the analytic conjecture to finiteness of optimal singletons on rational affine opens with closed period embeddings, assuming one arithmetic match per eligible system on a punctured complex line. **Neither test is proved.** The matching condition compares the orbit dimensions of independently chosen fibers. Only this condition has been reduced to dimension one.

**[A second route](POINTS.md#imposing-the-level-and-image-conditions-together)** restricts simultaneously to weight one, connected principal level four, and a period map that is itself a closed embedding. Lean proves that the point bound for these systems is equivalent to the analytic conjecture. Hodge indices may be negative. [At the canonical level](EMBEDDED.md), one can also restrict the base to affine hypersurface complements. The proof does not assume the existence of algebraic period images for arbitrary systems.

Lean proves [finiteness at each fixed intrinsic Hodge height](HEIGHT.md#bounded-height-on-smooth-bases) on every smooth irreducible base in the model. Two [equivalent open estimates](HEIGHT.md#two-equivalent-open-estimates) ask for a height-independent degree bound in the point test or a height bound restricted to optimal singletons with fixed factors allowed. The arithmetic test reduces to [countably many assertions](PROJECTIONS.md#rational-bases-and-finitely-many-variations-per-rank).

**[One equivalent open problem](PROJECTIONS.md)** concerns points alone. On affine hypersurface complements of dimension $d$, for each generically immersive weight-zero system satisfying the specified monodromy conditions, find a nonzero polynomial vanishing at all $x$ with $a(x)+d<a(X)$. [Lean proves the equivalence](ZilberPink/PolynomialZilberPink.lean). The existence of that polynomial in general is unproved. A separate [arithmetic test](ZilberPink/AffineRationalTest.lean) uses all optima on whole rational affine complements. For period dimension at most one on stable bases, it suffices to test [the thrice-punctured sphere](CURVES.md#one-arithmetic-base-for-period-dimension-at-most-one).

[The algebraic period-image statement](ZilberPink/AlgebraicZilberPink.lean) is equivalent in Lean to existence of algebraic period factorizations together with a degree bound independent of the height cutoff in the point test. Both are open in the library. Given a factorization, [the reduced analytic spaces are isomorphic](SHEAVES.md#algebraic-period-factorizations) and both atypical families coincide. [A piecewise regular map](SHEAVES.md#classifying-periods-without-a-factorization) classifies period fibers and computes all image dimensions unconditionally.

</details>

## Statement and hypotheses

The [analytic formulation](ZilberPink/AnalyticZilberPink.lean) uses reduced locally ringed spaces on the period closures as well as an integral local system. It is equivalent to the integral conjecture. [Worked elliptic examples](EXAMPLES.md) include a [rank-four system](ZilberPink/LegendreLiouville.lean) with a nonempty atypical locus satisfying the finite-union assertion. [Algebraicity of quadratic Legendre parameters](ZilberPink/LegendreAlgebraicity.lean) gives the result for every transcendental slope in that family. [Arithmetic examples](CM.md) include the shifted pair $t,t-1$, the pair $t,(2t-1)/(t+1)$ and a family specified by two equations in the modular invariants.

The [integral conjecture](ZilberPink/IntegralZilberPink.lean) uses a [sheaf of free integral lattices](SHEAVES.md) and a filtration on its complexified stalks. It is equivalent to the [coordinate statement](ZilberPink/ZilberPinkConjecture.lean). One [equivalent open problem](NONDENSITY.md) is a codimension bound on a nonempty open of each generically immersive base. The bound tests the case of full monodromy Lie algebra in weight zero and keeps possible interactions with constant Hodge structures.

Lean proves `integralZilberPink_of_jets : MovingJetTests → IntegralZilberPink`. **The premise is unproved.** It asks for a [moving adjoint realization](REALIZATION.md) and [interior, height and boundary estimates](ZilberPink/MovingImmersiveTests.lean) on ordinary powers of that same realization. The [analytic geometry in period coordinates](QUOTIENT.md#period-closures-on-arbitrary-smooth-bases) holds at every domain level.

For an irreducible subvariety $Y$ of $X$, let $a(Y)$ be the dimension of its generic Mumford–Tate domain and $p(Y)$ the dimension of the closure of its period image. Write $\delta(Y)=a(Y)-p(Y)$. A special $Y$ is [atypical](ZilberPink/AtypicalByDimension.lean) if either $\delta(Y)<\delta(X)$ or its **entire** period image lies in the singular part of the closure of the period image of $X$. The level is fixed in both tests. The conjecture says that the union of all such $Y$ equals the union of finitely many of them. This includes $p(Y)=0$.

The target follows [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4), with the closure convention of [the manuscript](../main.tex). The [scope guide](SCOPE.md#comparison-still-needed) explains which comparisons with the conventional analytic and algebraic period image are still missing.

## Results without the general comparison hypotheses

The [unconditional theorem](ZilberPink/IntegralZilberPink.lean) applies when the variation has rank at most three, $p(X)=0$, $a(X)\le 1$ or $p(X)=a(X)$. Other strong special cases concern the [moving orbit](ZilberPink/SMDomain.lean).

| Result | Starting point |
| --- | --- |
| Algebraicity of bounded class counts and transported loci | [ArcResolutionDone](ZilberPink/ArcResolutionDone.lean) |
| Analytic closures, dense attained regular periods and their dimensions on every subvariety | [SubperiodDimension](ZilberPink/SubperiodDimension.lean) |
| Proper Zariski closed inverse image of the singular locus at the chosen level | [PeriodGeometry](ZilberPink/PeriodGeometry.lean) |
| Finiteness of optima implies both numerical and combined finiteness and properness | [ZilberPinkReduction](ZilberPink/ZilberPinkReduction.lean) |
| Fixed parts, semisimplicity and small moving factors | [Monodromy](MONODROMY.md) |

### Reducing period dimension one to a curve

The [curve criterion](CURVES.md) tests finiteness of distinct exceptional periods without requiring the base itself to be a curve. On a nonconstant smooth curve the open problem is finiteness of points where the orbit dimension drops by at least two.

## Energy and arithmetic realization

On marked punctured planes the [Weil metric](ENERGY.md#weil-energy-on-marked-punctured-planes) attains the energy infimum in the specified differentiable class. On a fixed projected arithmetic curve the moving extension is equivalent to a [residue test on short words](TRACE.md#a-finite-arithmetic-test-on-a-fixed-curve). The arithmetic trace criterion holds in [rigid and reflection cases](TRACE.md#ordinary-rigidity-implies-arithmetic-realization) and under specified operations on their monodromy representations. Producing enough arithmetic matches in general is open. The [power criterion](POWERS.md) also needs a realization on a family and quantitative comparisons on powers.

- §§2–4 cover [traces](TRACE.md), [energy](ENERGY.md), [Galois actions on curves](COVERS.md) and [realization](REALIZATION.md).
- §§5–7 cover [filtered descent](DESCENT.md), [complex parameters](PARAMETERS.md) and [powers](POWERS.md).
- §§8–9 cover [comparison families](COMPARISON.md), [heights](HEIGHT.md), [jets](JETS.md), [sectors](SECTORS.md), [local dimension](GEOMETRY.md) and [quotient geometry](QUOTIENT.md).

[Mathematical scope and detailed proof map](SCOPE.md)

## Run the checks

The only direct library dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f), pinned to the release matching Lean 4.30.0. With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true CheckBKU.lean
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh ZilberPink
```

[Audit.lean](Audit.lean) prints the target, theorem types and the key records of premises. It checks that every proof module is imported and that the transitive axioms of every declaration in those modules are among `propext`, `Classical.choice` and `Quot.sound`. It rejects custom axioms, proof holes and additional native-evaluation axioms. The last command replays the safe, nonpartial declarations of the project and its imports in a fresh Lean kernel environment. Compiler-generated partial helpers are excluded. [GitHub Actions](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml) runs both checks on Linux.

An axiom list does not count theorem parameters or facts bundled in input structures. Inspect the types as well as the output of the axiom check. See also [Lean’s reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/).

### Frames on the punctured line

The [frame theorem](FRAMES.md) gives a regular connection and a constant filtration over the complex numbers, without any arithmetic hypothesis on the punctures or supplied system of differential equations. On a line with algebraic punctures, [one global comparison with an independent conjugate](ZilberPink/GaugeBoundedDescent.lean) is necessary and sufficient for an arithmetic filtered Lie realization. [A finite local test](ZilberPink/DiskGaugeOne.lean) suffices under a rigidity hypothesis. Producing the comparison remains open.

The [global test](FRAMES.md#polynomial-equations-for-descent) uses two inverse polynomial matrices of explicitly bounded degree. With local rigidity there is also a [finite test of algebraicity of scalars](FRAMES.md#joint-scalar-tests-for-arithmetic-descent-on-a-punctured-line) using jets of the horizontal filtration and the inverse Killing form.
