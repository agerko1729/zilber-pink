# Which complex parameters remain?

The [total-space construction](TUBES.md) uses local persistence of a Betti marking as the punctures move. Lean gives three sufficient tests for treating the remaining complex parameters. **All three tests are open.** The [rational point estimate](POINTS.md) is a separate open problem in every route.

| Hypotheses giving `AnalyticZilberPink ↔ RationalPointTest` | Lean theorem |
|---|---|
| Algebraic isolated punctures and persistence at separated configurations | [IntegralCentersConclusion](../ZilberPink/IntegralCentersConclusion.lean) |
| Algebraic isolated punctures and relatively algebraic marking germs | [MarkedGermConclusion](../ZilberPink/MarkedGermConclusion.lean) |
| Omission of ordinary trace values at exceptional configurations | [MotionReturnConclusion](../ZilberPink/MotionReturnConclusion.lean) |

The deleted set $P$ is finite in $\mathbb C$. Infinity is omitted too. A marked ordinary point $x$ is algebraic and lies outside $P$. A tuple specializes to another if every polynomial relation of the first tuple over $\overline{\mathbb Q}$ holds at the second.

The [trace criterion and its equivalent forms](MOTION.md) give a shorter sufficient hypothesis. For every normalized equation coming from a variation on a punctured line, all ordinary loop traces of all its conjugates over $\overline{\mathbb Q}$ should be integers. This is equivalent to the absence of universally exceptional finite configurations. It implies algebraicity of the isolated coefficients.

## A countable set of isolated configurations

[IsolatedData](../ZilberPink/IntegralCentersRecover.lean) concerns a presentation $(b,L)$. The coordinates of $b$ specify a rational differential equation, the punctures and auxiliary data. The matrix $L$ is the initial frame at $x$. Returns are integral. Among sufficiently close integral competitors $(b',L')$ where $b$ specializes to $b'$, the tuple $b'$ must equal $b$. The frame is allowed to change. No arithmetic relation on the frame or Hodge filtration on the competitors is required.

For [isolatedConfigurations](../ZilberPink/IntegralCentersPoles.lean) the center also has a normalized split logarithmic equation with the stated denominator and a polarized integral realization in frame $L$. Collect the finite puncture sets so obtained over all ranks, splitting types, list lengths, polynomial budgets, auxiliary dimensions and algebraic marks. This gives a **countable set of finite subsets** of the plane. The open proposition `AlgebraicIsolatedPoles` says that every member of every one of those subsets is algebraic.

[Approximation on a fixed marking](../ZilberPink/IntegralCentersMarked.lean) uses a local chart of a level of the loop and polarization equations. Choose a coordinate patch on the projection of that level onto **all** unmarked coordinates. At nearby parameters where its independent coordinates are algebraic, specializations fix those coordinates. A nearby integral competitor [lifts through the free frame](../ZilberPink/IntegralCentersLift.lean). Discreteness and the form correction return it to the same level. [Recovery on the patch](../ZilberPink/IntegralCentersApproach.lean) forces the remaining coordinates to agree. These isolated presentations retain the original marking on the selected loops.

* At transcendence degree at most one, [arithmetic loop realization](../ZilberPink/IntegralCentersCurve.lean) holds unless $P$ belongs to this countable set and contains a transcendental number. Such a configuration requires [infinite monodromy and period dimension one](../ZilberPink/MovingPuncturesNonconstant.lean).
* Under the algebraicity hypothesis, [three-point connection descent follows](../ZilberPink/RigidDataPoles.lean). The [reason](RIGIDITY.md#isolated-coefficients-and-deleted-points) is that a coefficient can be recorded as a deleted ordinary point.
* In higher transcendence degree, [SeparatedMarks](../ZilberPink/IntegralCentersStable.lean) asks for local persistence only at ordered pole tuples satisfying quantitative polynomial separation on their own arithmetic relation locus. The approximation argument reaches such parameters on the same marking. Closedness of the interior of the realizable locus then gives persistence at the original parameter.
* Alternatively, [PolynomialMarks](../ZilberPink/MarkedGermEquations.lean) asks for polynomial equations with **complex** coefficients defining the marking germ relative to the relation locus. Algebraic realizable tuples approach the center. Their complex Zariski closure is defined over the algebraic numbers and hence contains the entire relation locus of the center. A polynomial vanishing on the germ must vanish there. Holomorphic defining equations alone would not justify this step.

For related questions see [Esnault–Kerz, Theorems 1.1 and 5.11](https://arxiv.org/pdf/2408.13910v5), [Engel–Tayou, Theorem 1.2](https://math.dartmouth.edu/~stayou/Simpson_conjecture.pdf#page=2) and [Litt, Proposition 5.1.10](https://arxiv.org/pdf/2409.02234#page=38). No appeal to these references in the Lean terms supplies either general hypothesis. In particular, the compact-type restriction matters to using the Engel–Tayou algebraicity theorem.

## Finitely many ordinary traces

Here the omitted values are complex. The [test](../ZilberPink/MotionReturnTest.lean) uses coefficient conjugation by automorphisms of $\mathbb C/\overline{\mathbb Q}$. It concerns ordinary analytic continuation of the transformed differential equation. A conjugation can move the punctures. The loops are transported by allowed topological slides taking each puncture to its conjugate.

For each tested loop, [collect all its traces](../ZilberPink/MotionReturnDisk.lean) across these conjugations and slides. In **every** neighborhood of the original trace the set must miss uncountably many numbers. A meagre set of values, or a set with countably many imaginary parts, [suffices](../ZilberPink/MotionReturnOmissions.lean). One finite character-detecting list of loops suffices for each normalized presentation. The proof of [existence of such lists](../ZilberPink/ScottMotionCharacter.lean) uses words of length at most twice the square of the rank in a finite generating alphabet.

1. On any small complex line through the center of a chart for the arithmetic relations of the full presentation, all but countably many parameters lie on the arithmetic orbit. Extra relations can occur only at zeros of a countable list of analytic functions nonzero at the center. The [open mapping theorem on the line](../ZilberPink/ArithmeticOrbitDisk.lean) gives local constancy of each tested scalar trace unless its orbit values contain all but countably many values in some disk.
2. Constancy on the detecting list gives equality of whole characters. [Moving conjugates preserve algebraic monodromy constraints](../ZilberPink/MovingPuncturesReturn.lean), by a rational tensor detector. Semisimplicity and the span constraint give simultaneous conjugacy. By [continuity of the intertwiner space on the conjugacy orbit](../ZilberPink/ScottMotionIntertwiner.lean) and compactness, one intertwiner can be taken near the identity on the whole chart. This gives [adjusted integral frames](../ZilberPink/PunctureAlignCriterion.lean).
3. [Local sections of coordinate projections](../ZilberPink/ArithmeticProjectionPrefix.lean) lift nearby specializations of the punctures alone to the full tuple. [Relative closedness of realizability](../ZilberPink/PunctureMarksClosure.lean) and the marking correction give persistence. Applied to the moving adjoint, this yields a [moving loop realization on an arithmetic total space](../ZilberPink/PunctureAlignPersistent.lean).

[ExceptionalTraceTest](../ZilberPink/MotionReturnConclusion.lean) asks for the omission property on the moving adjoint at one algebraic mark per full weight-zero system. It only tests configurations exceptional on every envelope and containing a transcendental puncture. At transcendence degree one, only the isolated configurations remain. This approach uses neither of the first two rows of the table. It gives no comparison between dyadic Galois traces and ordinary conjugated traces.

## Unconditional monodromy criteria

### Rigid meridians on moving punctured planes

Take any parameter of a pointed family of punctured planes and any integral polarized variation on that fiber. For each finite puncture and for infinity, choose a meridian in a [generating circuit](../ZilberPink/ScottGenerators.lean). Let $T_i$ be its ordinary return matrix and let $\mathfrak h$ be the complex Lie algebra of algebraic monodromy in this marking. The following condition suffices for a finite braid orbit of the **entire** trace character.
$$
\sum_i\big(\dim\mathfrak h-\dim\{X\in\mathfrak h:T_iX=XT_i\}\big)\le 2\dim\mathfrak h.
$$
[MeridianOrbitFamily](../ZilberPink/MeridianOrbitFamily.lean) proves both the scalar lifting test and the existence of a moving integral extension over a subgroup of finite index. A sum of [residue ranks](../ZilberPink/MeridianOrbitResidue.lean) for the moving adjoint in a normalized split realization can certify the inequality. No algebraicity, separation or persistence condition on the parameter is used. The ordinary mark may move, and the punctures may be permuted.

Each parameter loop [acts by a homeomorphism of the plane](../ZilberPink/MeridianOrbitAction.lean) which is a translation near each puncture and the identity near infinity. [Two meridians for the same point](../ZilberPink/MeridianOrbitLocal.lean) are conjugate. Thus the action permutes their conjugacy classes. The same holds in the [completed split sequence](../ZilberPink/MeridianOrbitCompleted.lean) because each profinite conjugacy class is compact. Under the rank bound, [Scott's argument for the moving Lie algebra](../ZilberPink/MeridianOrbitRigidity.lean) gives algebraic trace values after any field embedding of the dyadic numbers into the complex numbers. Here quasi-unipotence follows from the punctured-line variation. Countability and the continuous compact group action give finiteness for the moving character and hence for the original one.

For any finite geometric orbit, the original integral representation [embeds in the restriction of a representation of the tube group](../ZilberPink/MeridianOrbitBetti.lean). The embedding has a left inverse over the integers, which need not intertwine the representations. [Adding the mark as another coordinate](../ZilberPink/MeridianOrbitEnvelope.lean) puts every pointed plane on a stable model. Consequently the centralizer inequality implies [stable Betti inclusion](../ZilberPink/MeridianOrbitStable.lean) for any complex punctures and mark. More generally, [one such test on a direct image](../ZilberPink/MeridianOrbitRestriction.lean) suffices for primitive inclusion on any given faithful spread of the original smooth base. This uses a curve surjecting on ordinary fundamental groups. The test is on the monodromy Lie algebra of the direct image.

These results concern ordinary representations and the braid orbit problem in [§§3–5](../../main.tex). The resulting integral inclusion carries no assertion that the total representation admits a compatible Hodge filtration. The centralizer inequality is a restriction on the system.

### Obtaining a variation on the total space

At an algebraic ordinary mark the same centralizer bound [gives a moving loop realization](../ZilberPink/PunctureAlignLie.lean). This includes a polarized integral variation on an arithmetic base and an inclusion of the moving adjoint on ordinary loop representations over $\mathbb C$. It allows arbitrary complex punctures. No de Rham or étale comparison for that total variation follows from this statement.

The argument is different from simply extending an integral representation. For coefficient conjugates, the normalized residues control the conjugacy classes of [local ordinary monodromy](../ZilberPink/ScottMotionMeridian.lean). Constraints on the algebraic monodromy group, the absence of fixed vectors on the moving Lie algebra and the rank bound imply [algebraicity of the moved traces](../ZilberPink/ScottMotionArithmetic.lean). Therefore the disk omission test holds. Persistence supplies Hodge filtrations for the [total-space result](TUBES.md).

For the original variation, the [scalar rigidity criterion](../ZilberPink/PunctureAlignScott.lean) requires irreducibility and the strict inequality
$$
\sum_i\operatorname{codim}_{\mathrm{Mat}_r(\mathbb C)}
  \{X:T_iX=XT_i\}<2r^2.
$$
This also gives algebraicity of the moved traces and persistence. In the [finite monodromy case](../ZilberPink/MovingPuncturesArithmetic.lean), the algebraic monodromy closure already consists of integral matrices, so the conjugated frame itself suffices. The [rigidity guide](RIGIDITY.md) explains the role of Scott's inequality and the related work on rigid local systems.
