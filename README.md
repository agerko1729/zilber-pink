# A conditional approach to Zilber–Pink for integral variations of pure Hodge structure

**Unrefereed, conditional proof proposal.** The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0) for polarizable integral variations of pure Hodge structure on a smooth irreducible quasi-projective complex variety. It includes special subvarieties of period dimension zero and the singularity condition on the period image.

[Read the PDF](integral-zilber-pink.pdf) · [LaTeX source](main.tex) · [Source ZIP](arxiv-source.zip) · [Review and open verification questions](REVIEW.md)

## Lean formalization

**The general conjecture remains unproved in Lean.** The [formal statement](lean/ZilberPink/AnalyticZilberPink.lean) concerns a single pure weight and includes period dimension zero and singularities of the reduced period closure.

The [main Lean equivalence](lean/ZilberPink/ZilberPinkFactors.lean) separates two outstanding tasks.

1. Prove [one uniform denominator bound](lean/FACTORS.md) for each short list of moving systems on a principal open of complex affine space. At a point of excessive orbit-dimension loss, a certificate for **any one pair** in the list suffices. This bound is equivalent to analytic finiteness.
2. Construct [algebraic period images](lean/SHEAVES.md#levels-in-the-generic-group) in general. For a supplied image, Lean identifies the reduced period spaces and their atypical families at the chosen level. Changing levels can change which periods are singular.

| Unconditional result | Scope |
| --- | --- |
| [Zilber–Pink for split ternary factors](lean/FACTORS.md#unconditional-finiteness-for-split-ternary-ideals) | Full monodromy Lie algebra of dimension at most six, with rational three-dimensional simple ideals isotropic over $\mathbb Q$ |
| [Arithmeticity in every codimension](lean/SPECTRA.md#arithmetic-special-subvarieties-for-permuted-factors) | Special subvarieties for moving adjoints with rational three-dimensional ideals on arithmetic principal opens, without isotropy or a dimension bound |
| [Zilber–Pink for elliptic pairs](lean/ZilberPink/EllipticModularConclusion.lean) | Two arbitrary elliptic systems on the same smooth complex base, also under regular pullback |
| [Strict-drop divisors in Legendre powers](lean/CM.md#divisors-and-contractions-to-arithmetic-curves) | Finitely many on which every varying parameter still varies |
| [Bounded Hodge height](lean/HEIGHT.md#bounded-height-on-smooth-bases) | Optimal finiteness for each fixed height cutoff |

The [axiom audit](lean/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`. It checks every project declaration. The workflow also replays the safe, nonpartial declarations in the import closure in a fresh kernel. **An axiom audit does not discharge theorem hypotheses.**

[Build and check the Lean project](lean/README.md) · [Proved results and remaining obligations](lean/SCOPE.md) · [Galois action on curves](lean/COVERS.md) · [Graph comparisons in §8](lean/COMPARISON.md) · [Local dimension in §9](lean/GEOMETRY.md) · [Automated checks](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml)

<details>
<summary>Other proved reductions and guides by topic</summary>

**The general conjecture remains unproved in Lean.** [The algebraic period-image statement](lean/ZilberPink/AlgebraicZilberPink.lean) is equivalent in Lean to existence of algebraic period factorizations together with a degree bound independent of the height cutoff in the point test. Both are open in the library. Given a factorization, [the reduced analytic spaces are isomorphic](lean/SHEAVES.md#algebraic-period-factorizations) and both atypical families coincide. [A piecewise regular map](lean/SHEAVES.md#classifying-periods-without-a-factorization) classifies period fibers and computes all image dimensions unconditionally.

**[An equivalent estimate at one fiber](lean/PROJECTORS.md)** asks for a single denominator bound per moving system. At every point a rational projector with that bound must certify an upper bound for the Hodge orbit dimension within the dimension of the base. Lean constructs exact projectors at every point. The uniform estimate allowing this error remains open.

[Finiteness of optima for curves in all Legendre powers](lean/CM.md#two-disjoint-matches-on-a-surface) now reduces to two tests on algebraic points of curves defined over the algebraic numbers, in the third and fourth powers. Both tests are open in Lean.

**Unconditional results** include [arithmeticity of special subvarieties for moving factors of rank at most three on arithmetic affine principal opens](lean/SPECTRA.md#arithmetic-special-subvarieties-in-small-moving-factors) and [ordinary trace integrality for rational three-dimensional monodromy ideals](lean/SPECTRA.md#ordinary-conjugate-spectra-for-permuted-three-dimensional-ideals). With the indicated site or compactness hypotheses, the [denominator of the full Lie projector and Hodge height bound one another polynomially](lean/PROJECTORS.md#comparing-the-denominator-with-hodge-height). A [test on $2(d+1)$ Legendre factors](lean/POINTS.md#how-many-summands-suffice-for-finiteness) is equivalent to finiteness of optima for the pointwise elliptic systems of period rank at most $d$. That test remains open in general.

**[An open estimate on two fibers](lean/POINTS.md#two-fibers-suffice-for-the-open-growth-tests)** is equivalent to the analytic conjecture. Take any of the specified moving weight-zero systems on a complex principal open $B$ of dimension $d$. In every Zariski dense subset of $B$, find $x,y$ satisfying

$$
a(x,y)-a(x)\ \ge\ a(B)-d.
$$

Here $a$ denotes the Hodge orbit dimension for the joint fiber, the first fiber, or the generic fiber of $B$, respectively. Lean proves [the equivalence](lean/ZilberPink/ZilberPinkPairs.lean). The lower bound remains open. For the [algebraic formulation](lean/ZilberPink/GenericLevelImages.lean) at levels inside the generic group one also needs algebraic period images. [A fixed summand can be handled](lean/POINTS.md#a-single-square-for-eliminating-a-fixed-summand) by proving optimal finiteness on all closed inputs of the moving system’s square.

**[Three open premises](lean/CERTIFICATES.md)** suffice for the [analytic conjecture](lean/ZilberPink/ZilberPinkCertificates.lean). One is a [finite Jacobian rank test](lean/MOTION.md#an-equivalent-first-order-test) for each normalized differential equation on a punctured line. The other two bound a single Hodge tensor at specified points of systems on rational affine opens. Lean proves the trace test [in every rank up to three](lean/SPECTRA.md) for arbitrary complex punctures, and for higher-rank systems obtained as virtual tensor subquotients of systems that pass. For each eligible integer relation ideal, [a finite test of minors](lean/CERTIFICATES.md#an-integer-identity-and-a-finite-test) works with any generating set. The universal trace claim and both point bounds remain open.

**[Unconditional case for elliptic pairs](lean/CM.md#arbitrary-integral-elliptic-variations).** Lean proves [Zilber–Pink for the direct sum](lean/ZilberPink/EllipticModularConclusion.lean) of any two polarized integral variations of elliptic type in the model, including all regular pullbacks and eligible arithmetic levels. It constructs a correspondence with finite fibers over the base, using the [Legendre square](lean/CM.md#finiteness-on-the-legendre-square) and uses the formalized [André theorem](lean/ZilberPink/AndreLegendre.lean) on pairs of CM points. Longer sums are covered when their generic orbit dimension is at most two. At orbit dimension at most three, [finiteness of optima](lean/CM.md#every-nonarithmetic-input-in-the-legendre-cube) holds for every irreducible closed input in a Legendre power that is not defined over the algebraic numbers.

Further checked cases cover [arithmetic curves in every Legendre power of size at least three](lean/CM.md#arithmetic-curves-in-all-modular-powers) and [hypersurfaces with controlled real directions at infinity](lean/CM.md#algebraic-slopes-at-infinity). The [ordinary trace comparison](lean/SPECTRA.md#ordinary-conjugate-traces-in-rank-three) also holds in any rank with monodromy dimension at most five.

[Arithmetic descent](lean/RIGIDITY.md#the-original-and-moving-connections) of the original connection on a line punctured at algebraic numbers is equivalent to joint descent of the moving connection, filtration and bracket. This holds for rank at most three, finite monodromy, and irreducible positive rigidity index. In rank two with positive period dimension the [original filtration also descends](lean/RIGIDITY.md#arithmeticity-in-rank-two). [On the three-punctured sphere](lean/RIGIDITY.md#simple-moving-factors-and-remaining-three-point-tests) the unproved connection tests reduce to finite lists of moving systems in rank six and ranks at least eight. A [centralizer test](lean/ZilberPink/AdjointMeridianLie.lean) on any algebraically punctured line gives both arithmeticity of the connection and a finite Galois orbit of the dyadic character.

[Three tests for complex parameters](lean/ISOLATION.md) use isolated punctures, local marking germs or ordinary loop traces. A [bound on monodromy centralizers](lean/ZilberPink/PunctureAlignLie.lean) gives an unconditional arithmetic realization of moving monodromy on arbitrarily punctured lines. The general tests remain open.

[Global arithmetic realization](lean/TUBES.md) holds for the moving monodromy of all integral fiber variations outside one meagre set in a smooth arithmetic family of punctured lines. In dimension one the set is countable. The [remaining complex matching test](lean/ZilberPink/TubeExceptionalMatch.lean) asks only about punctures exceptional on every arithmetic envelope. At transcendence degree at most one, only countably many finite configurations can be exceptional. The matching and rational point tests are unproved.

**[An equivalent pair of open claims](lean/TUBES.md#changing-the-coefficient-embedding).** Lean proves the analytic conjecture equivalent to the rational point test together with invariance of a universal orbit bound under conjugating the coefficients of the base equation. The [generic coefficient theorem](lean/ZilberPink/StrataTubeConclusion.lean) gives one arithmetic comparison target on a nonempty Zariski open unconditionally for a residual set of coefficient parameters.

[Local families](lean/LEAVES.md#a-local-variation-over-the-joint-level) on punctured lines have opposed, polarized Hodge filtrations near the center of the marked monodromy and polarization level. For the moving adjoint, Lean constructs an integral variation on the local total space. The [change of parameter](lean/PATCHES.md) has two criteria, including one for one-dimensional arithmetic relation loci that uses no descent hypothesis. The general arithmetic orbit estimate and persistence at arbitrary complex parameters are unproved.

**[Two remaining tests](lean/POINTS.md).** A [Lean theorem](lean/ZilberPink/MatchingOneConclusion.lean) reduces the analytic conjecture to finiteness of optimal singletons on rational affine opens with closed period embeddings, assuming one arithmetic match per eligible system on a punctured complex line. **Neither test is proved.** The matching condition compares the orbit dimensions of independently chosen fibers. Only this condition has been reduced to dimension one.

**[A second route](lean/POINTS.md#imposing-the-level-and-image-conditions-together)** restricts simultaneously to weight one, connected principal level four, and a period map that is itself a closed embedding. Lean proves that the point bound for these systems is equivalent to the analytic conjecture. Hodge indices may be negative. [At the canonical level](lean/EMBEDDED.md), one can also restrict the base to affine hypersurface complements. The proof does not assume the existence of algebraic period images for arbitrary systems.

**[Descent on punctured lines](lean/FRAMES.md#polynomial-equations-for-descent).** For the moving Lie system on a line with algebraic punctures, arithmetic descent is equivalent to solving finitely many polynomial equations for a change of frame to one independent conjugate. Lean proves explicit degree bounds. For a rigid filtered germ there is also a finite scalar test using the inverse Killing form. General solvability remains unproved.

[Finiteness for each fixed intrinsic height](lean/HEIGHT.md#bounded-height-on-smooth-bases) holds for special subvarieties and optima on arbitrary smooth bases in the model. Two [equivalent estimates](lean/HEIGHT.md#two-equivalent-open-estimates) make the missing uniformity precise.

The [analytic formulation](lean/ZilberPink/AnalyticZilberPink.lean) tests smoothness using the sheaf of holomorphic functions on the classical period closure. [Worked elliptic examples](lean/EXAMPLES.md) include a [rank-four system](lean/ZilberPink/LegendreLiouville.lean) with a nonempty atypical locus satisfying the finite-union assertion. [Algebraicity of quadratic Legendre parameters](lean/ZilberPink/LegendreAlgebraicity.lean) gives the result for every transcendental slope in that family. [Arithmetic examples](lean/CM.md) include the shifted pair $t,t-1$, the pair $t,(2t-1)/(t+1)$ and a family specified by two equations in the modular invariants. The [integral statement](lean/ZilberPink/IntegralZilberPink.lean) uses a [lattice sheaf and filtered complexified stalks](lean/SHEAVES.md) on a smooth complex coordinate model. It is equivalent to a [non-density problem](lean/NONDENSITY.md). A separate [sufficient arithmetic premise](lean/ZilberPink/MovingImmersiveTests.lean) asks for a realization and quantitative estimates on its powers. See the [scope guide](lean/SCOPE.md#comparison-still-needed) for the remaining comparison with the algebraic period image.

**[One equivalent open problem](lean/PROJECTIONS.md)** concerns points alone. On affine hypersurface complements of dimension $d$, for each generically immersive weight-zero system satisfying the specified monodromy conditions, find a nonzero polynomial vanishing at all $x$ with $a(x)+d<a(X)$. [Lean proves the equivalence](lean/ZilberPink/PolynomialZilberPink.lean). The existence of that polynomial in general is unproved. A separate [arithmetic test](lean/ZilberPink/AffineRationalTest.lean) uses all optima on whole rational affine complements. For period dimension at most one on stable bases, it suffices to test [the thrice-punctured sphere](lean/CURVES.md#one-arithmetic-base-for-period-dimension-at-most-one).

| Where to look | What Lean checks |
| --- | --- |
| [Unconditional cases](lean/ZilberPink/IntegralZilberPink.lean) | Rank at most three, period dimension zero, orbit dimension at most one, or period dimension equal to the full generic orbit dimension |
| [Period dimension one](lean/CURVES.md) | Algebraicity of the equal-period relation, a projective curve classifying periods on a dense open, and a test of finiteness on any smooth curve with nonconstant period |
| [Period images](lean/QUOTIENT.md#period-closures-on-arbitrary-smooth-bases) | Analytic image closures of every irreducible subvariety, including singular ones. For the base, the singular preimage is Zariski closed and proper at the chosen level. |
| [Dirichlet energy](lean/ENERGY.md#the-reciprocal-sign-for-the-whole-energy-infimum) | Weak subharmonicity of $-1/E$ for positive $C^1$ energy infima on moving punctured planes, without assuming harmonic minimizers exist |
| [Character covers](lean/ENERGY.md#the-character-cover-and-its-reduction) | A polynomial precision test for an integral character and its reduction to have the same stabilizer, under explicit degree, height and initial energy bounds |
| [Weil metric](lean/ENERGY.md#weil-energy-on-marked-punctured-planes) | Attainment of the energy infimum on punctured planes with a bound depending only on rank and puncture count |
| [Bounded integral Hodge classes](lean/ZilberPink/ArcResolutionDone.lean) | Algebraicity of bounded counts, tensor orbit loci and transported group containment on arbitrary smooth models |
| [Reduction to arithmetic](lean/ZilberPink/ZilberPinkReduction.lean) | Finiteness and properness of the numerical and combined loci at every domain level from arithmetic realization with estimates on ordinary powers |
| [Arithmetic curves](lean/TRACE.md#a-finite-arithmetic-test-on-a-fixed-curve) | An exact residue criterion for finite trace orbit. The production of sufficiently many matching residues remains open. |
| [Trace](lean/TRACE.md), [descent](lean/DESCENT.md) and [realization](lean/REALIZATION.md) | Filtered comparison and realization on products of dominant targets, reducing the remaining test to one moving subsystem |
| [Complex parameters](lean/PARAMETERS.md#propagation-at-a-generic-complex-parameter) | Nearby separated parameters and finite orbit given an analytic locus, arithmetic leaf germs, approaching twists and finite orbit in the separated case |
| [Powers](lean/POWERS.md), [heights](lean/HEIGHT.md), [jets](lean/JETS.md) and [sectors](lean/SECTORS.md) | Conditional arithmetic estimates and the deductions from them |

</details>

## What the claim depends on

Theorem 1.1 assumes the comparison results used from three OpenAI preprints at the [pinned revision](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). The manuscript does not establish those results independently. In particular, the trace comparison in Lemma 2.2 and the filtered descent test in Lemma 5.4 are proposed extensions that also need independent checking. There is no claim of an unconditional or formally verified solution, effectivity, or priority.

## Where to start

- §1 states the conjecture and explains the dependencies. Appendix B links each principal input to the cited source.
- §§2–7 construct an arithmetic system whose restriction contains the Lie algebra of connected monodromy. Proposition 7.1 states exactly which inclusion is needed.
- Readers interested in the finiteness deduction can start with Proposition 7.1 and the comparison hypothesis of Theorem 8.1, then read §§8–9. The last argument is in §9.3.

## Build

The ZIP contains the same standalone `main.tex` as this repository. The bibliography is inline. No other project files or shell escape are required. A TeX Live build command is

```sh
latexmk -xelatex -halt-on-error main.tex
```

The distributed PDF was built and checked with Tectonic 0.17.0 (XeTeX). Run `tectonic main.tex` to produce `main.pdf`. Page breaks may vary with the TeX distribution.

## Provenance

OpenAI's Codex was used to develop and write the arguments and to review the draft. The reviews were automated. The byline is blank. This release has not been submitted to arXiv.
