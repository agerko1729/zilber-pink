# The atypical locus in period dimension one

This guide concerns a smooth irreducible base $X$, a variation $V$ and a fixed rational [domain level](ZilberPink/IntegralPresentation.lean) $\Gamma$ containing the monodromy group. The base may have any dimension. The finite-union test uses the singularities of the **entire** period-image closure at this level. See [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) for the motivating conjecture, and [the quotient guide](QUOTIENT.md) for the remaining comparison with analytic image germs.

## The reduction

Let $\Phi$ be the period map in this quotient, $T$ the singular locus of its image closure, $a(x)$ the orbit dimension of the point group and $g(x)$ the dimension of that group. Write $a(X)$ and $g(X)$ for their maxima. In period dimension one the [exact point locus](ZilberPink/ACLCombined.lean) is

$$
\{x:a(x)+2\leq a(X)\}\ \cup\ \{x:g(x)<g(X),\ \Phi(x)\in T\}.
$$

Take a regular map $f:C\to X$ from a smooth irreducible curve inducing a surjection on fundamental groups, as supplied by [the curve construction](MONODROMY.md). [`finite_union_iff_curve_one`](ZilberPink/ACLCriterion.lean) proves that the finite-union conjecture for this $V$ and $\Gamma$ holds **if and only if** all three conditions hold.

1. The pulled-back variation on $C$ has finitely many optimal subvarieties for the defect $a(Z)-\dim Z$.
2. Finitely many $t\in C$ satisfy $g(f(t))<g(X)$ and $\Phi(f(t))\in T$.
3. The individual fibers of $\Phi$ meeting the displayed point locus are Zariski closed in $X$.

On a compact base [condition 1 alone is equivalent](ZilberPink/ACLCriterion.lean) to the conjecture. It also suffices in general given Zariski closedness of the preimage of $T$ and of the fibers meeting the numerical locus. In all these equivalences numerical finiteness separately and properness of both loci follow from the finite-union assertion. The criterion does not prove condition 1 for arbitrary variations on curves.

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
