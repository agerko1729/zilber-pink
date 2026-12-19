# The atypical locus in period dimension one

This guide concerns a smooth irreducible base $X$, a variation $V$ and a fixed rational [domain level](ZilberPink/IntegralPresentation.lean) $\Gamma$ containing the monodromy group. The base may have any dimension. The finite-union test uses the singularities of the **entire** period-image closure at this level. See [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) for the motivating conjecture, and [the quotient guide](QUOTIENT.md) for the remaining comparison with analytic image germs.

## The reduction

Let $\Phi$ be the period map in this quotient, $T$ the singular locus of its image closure, $a(x)$ the orbit dimension of the point group and $g(x)$ the dimension of that group. Write $a(X)$ and $g(X)$ for their maxima. In period dimension one the [exact point locus](ZilberPink/ACLCombined.lean) is

$$
\{x:a(x)+2\leq a(X)\}\ \cup\ \{x:g(x)<g(X),\ \Phi(x)\in T\}.
$$

Take a regular map $f:C\to X$ from a smooth irreducible curve inducing a surjection on fundamental groups, as supplied by [the curve construction](MONODROMY.md). [`finite_union_iff_two_tests_one`](ZilberPink/ACPCriterion.lean) proves that the finite-union conjecture for this $V$ and $\Gamma$ holds **if and only if** both conditions hold.

1. The pulled-back variation on $C$ has finitely many optimal subvarieties for the defect $a(Z)-\dim Z$.
2. Finitely many $t\in C$ satisfy $g(f(t))<g(X)$ and $\Phi(f(t))\in T$.

On a compact base [condition 1 alone is equivalent](ZilberPink/ACLCriterion.lean) to the conjecture. It also suffices in general given Zariski closedness of the preimage of $T$. The [individual fibers](ZilberPink/ACPFiber.lean) are always Zariski closed under the stated rank and level hypotheses. In all these equivalences numerical finiteness separately and properness of both loci follow from the finite-union assertion. The criterion does not prove condition 1 for arbitrary variations on curves.

Condition 1 by itself is [equivalent](ZilberPink/ACPOptima.lean) to finite optima inside **every** Zariski-closed input in $X$ and to finiteness of the numerical locus in the sense of finitely many maximal members covering it. Indeed, an optimum strictly inside an irreducible component of its input drops $a$ by at least two. Its special closure contributes to the numerical locus. The optimum is a component of the intersection of this closure with the input.

## Why one curve suffices

* The period rank of the curve image is maximal. [Rank zero is equivalent to finite monodromy](ZilberPink/ACLCurve.lean), so a surjection on fundamental groups detects positive rank. A full-rank germ in the curve image and [analytic continuation](ZilberPink/ACLFull.lean) identify the closure of its period image with the whole closure.
* In period dimension at most one, both the closure and its singular locus have [local analytic equations](ZilberPink/ACLAnalytic.lean). The preimage of $T$ is [proper](ZilberPink/ACLOmitted.lean). The curve attains all but finitely many periods. At rank one each of its period fibers is finite.
* Equal periods give rationally conjugate groups, hence equal [orbit dimensions](ZilberPink/ACLFlag.lean) and [group dimensions](ZilberPink/ACLGroup.lean). For a test constant on fibers, [counting values is equivalent to counting points of the curve](ZilberPink/ACLFiber.lean).
* [Every proper special subvariety](ZilberPink/ACLSpecial.lean) has constant period. Every qualifying member is maximal. Over a qualifying value with closed fiber, each member is an irreducible component of the fiber. Conversely a finite union makes each such fiber a finite union of the members it contains. This gives the [two directions of the fiber criterion](ZilberPink/ACLTest.lean).

## Image closure and fibers on a projected curve

Let a curve come with a finite covering of a punctured affine
line and local holomorphic inverses as specified by
[`CurveProjection`](ZilberPink/AAGCurveDefs.lean). Map it regularly
into the smooth irreducible base of a variation and take periods
in the chosen rational domain quotient.

* [Local analytic closure](ZilberPink/ACKClosure.lean) gives finite
  holomorphic equations in flag parameters for the closure of
  these periods. Around any quotient point, every **other**
  sufficiently close point in this closure is attained and is
  regular of dimension one.
* [Finite omissions](ZilberPink/ACKOmitted.lean) shows that only
  finitely many values are added by taking the closure.
* [Finite fibers](ZilberPink/ACKFiber.lean) applies to an
  irreducible projected curve. If the period rank on the Zariski
  closure of its image in the base is nonzero, the inverse image
  of any one period class in the curve is finite. More generally,
  the inverse image of any compact analytic subset of the quotient
  is finite or is the entire curve.

The parameter and its reciprocal cover the line using two
closed unit disks. Above each punctured neighborhood the
finite covering splits into finitely many holomorphic branches
after a common power substitution. The [disk
dichotomy](ZilberPink/ACIEscape.lean) handles each branch, even
at a period value attained only as a limit. Compactness of the
two parameter disks reduces the local image to finitely many
holomorphic arc germs in quotient coordinates. It also gives
a [global finite family of punctured disks](ZilberPink/ACKGlobal.lean)
whose smaller punctured disks cover the source. Each can add at
most one omitted period. Compact analytic targets give continuation
at each puncture by the identity theorem.

Local isolation of singular classes does not itself give
finiteness of those classes in a noncompact quotient.

## Algebraicity of period fibers

For period rank at most one, [every compact analytic subset of the quotient](ZilberPink/ACPFiber.lean) has Zariski-closed preimage. This includes every singleton. Compactness of the **target subset** supplies a cluster value if a holomorphic punctured disk meets the subset arbitrarily near its center. The [disk extension and identity theorem](ZilberPink/ACKCompact.lean) then put an entire punctured neighborhood in the preimage.

Here is the [algebraicity criterion](ZilberPink/ACPClosed.lean). Suppose a subset is classically closed, admits a single holomorphic equation on every plot germ, and passes this punctured-disk test. On any irreducible base where it is proper it has empty classical interior. Project a Zariski open of that base by Noether normalization. A finite intersection of dense open sets gives [an omitted value](ZilberPink/ACPEmpty.lean). The [product of the sheet equations](ZilberPink/ACPSheets.lean) defines the projected set on the principal open. On each line through the omitted value, [all sheets lift](ZilberPink/ACPBranch.lean) after a local power substitution. Punctured-neighborhood avoidance propagates along the line and through the reciprocal coordinate at infinity. Thus [each intersection is finite](ZilberPink/ACPRays.lean). The polynomial argument below then [rules out Zariski density](ZilberPink/ACPNondense.lean). Apply this to the closures of the finitely many irreducible pieces of the subset with its induced Zariski topology.

### Finite intersections with lines through one point

[`Coordinates.exists_poly_of_radial_finite`](ZilberPink/ACOSeparation.lean)
concerns a subset of a principal open of complex affine space. At
each point of the open, membership must be given locally by a
**single** scalar holomorphic equation. If every complex line
through one point of the open outside the set has finite
intersection with it, some nonzero polynomial vanishes on the
whole set. The intersection sizes need no uniform bound. The
conclusion gives containment in a proper algebraic hypersurface.

Invert the radial parameter and clear the denominator defining
the open. The resulting vertical roots grow at most linearly.
Preparation makes each root persist under perturbations. Baire
gives one open piece on which the roots avoid the omitted divisor
uniformly. Near a generic parameter on that piece finitely many
holomorphic graphs cover all roots. The jet dimension estimate
then gives a nonzero polynomial whose product with the divisor
equation has contact of order greater than its degree on every
graph. Its modulus divided by a suitable power of the distance
to the parameter is small both there and at infinity. A positive
maximum farthest from the parameter would persist along the
complex line through those two points by scalar openness on an
analytic germ. This contradicts the choice of maximum. Finally
specialize a nonzero vertical coordinate and return to the
original affine space.

The main intermediate declarations in `Coordinates.Radial` are
`Family.exists_branches`, `exists_contact`,
`Family.vanishes` and `Family.exists_polynomial`.

### Obtaining a single equation for the period test

[`Variation.exists_domain_equation`](ZilberPink/ACSPreimage.lean)
gives one holomorphic equation on the base near each point
over an analytic subset of the chosen domain quotient. It
assumes a smooth irreducible model, the domain level and
ambient period rank at most one. The proof passes to an
integral presentation to bound the differential rank of
separating quotient coordinates. If the period germ leaves
the subset, a curve with the same local image sees one of
the defining equations vanish only at its center. This
equation suffices on the entire image germ.
`Variation.principal_domain_preimage` gives the resulting
single equation along every holomorphic plot. Compactness
of the target subset is unnecessary for this local step.
