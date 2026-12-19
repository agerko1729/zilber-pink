# Energy and integral characters on a punctured line

The [manuscript, §3](../main.tex) uses positivity, short traces, variation of the minimum and a mass estimate to lift characters. Lean proves the marked-fiber estimates below. **Variation of the actual minimum and construction of the global character covers with the required bounds remain open.**

## Marked fiber

Let $P$ be a nonempty set of $q$ finite punctures. Fix a base point in $\mathbb C\setminus P$ and a point above it on a connected regular covering. In [the hypotheses](ZilberPink/YXConclusion.lean) the group $F$ acts freely on the right and transitively in each fiber. Assume the punctures and the base point have absolute values at most $e^t$ and pairwise distances at least $e^{-t}$, for $t\ge0$. There [always exists](ZilberPink/YFFinite.lean) such a $t$. The pole of the affine chart accounts for the puncture at infinity.

For a rank $r$ complex matrix representation $\rho$ of $F$, a [metric](ZilberPink/YHCover.lean) is a positive Hermitian matrix function $H$ with continuously differentiable local forms in flat coordinates and

$$
H(xg) = \rho(g)^* H(x)\rho(g).
$$

Lean constructs [at least one such metric](ZilberPink/YXExist.lean) for every representation. Put $\epsilon=e^{-t}/(32(q+2)^2)$ and $R=e^t+\epsilon$. The [compact region](ZilberPink/YXCore.lean) has $|z|\le 4R$ and $|z-a|\ge\epsilon/2$ for every $a\in P$. Write $E_c$ for the infimum over metrics on the entire cover of the integral over this region of

$$
\sum_{b=x,y}\operatorname{Re}\operatorname{tr}\big(H^{-1}H_b H^{-1}H_b^*\big).
$$

This [density descends](ZilberPink/YHBase.lean) and [is integrable on compact sets](ZilberPink/YXCompact.lean). A [change of marking](ZilberPink/YFMarking.lean) preserves it. Two semisimple representations with the same character give identical sets of densities.

## Short traces and positive energy

There is a [generating set](ZilberPink/YXGenerators.lean) of at most $2q$ elements, independent of the representation and the rank. For any product $g$ of $n$ letters from this set and its inverses, [`short_traces`](ZilberPink/YXConclusion.lean) gives

$$
\log(1+|\operatorname{tr}\rho(g)|)\le
\log(1+r)+nC(q,t)\sqrt{E_c},
\qquad C(q,t)=1536\cdot600000\,q(1+t+\log(q+1)).
$$

The proof uses the following route through §3.2.

1. [Rotate](ZilberPink/YXRotate.lean) to separate the projections of the punctures. Take sections on the two open sets obtained by cutting along opposite rays. Their transition labels [generate](ZilberPink/YXConnected.lean) by connectedness and are [sampled by a finite set](ZilberPink/YXFinite.lean). For each label six straight segments suffice.
2. The square of the gradient of the [logarithmic norm](ZilberPink/YHNorm.lean) of a fixed nonzero vector is bounded by the density. Adjacent disks along the lifted segments give bounds on the change of its mean. The [number of disks](ZilberPink/YXCost.lean) grows at most linearly in $1+t$ for fixed $q$.
3. [Equivariance](ZilberPink/YWGrowth.lean) makes the final average agree with the initial one for a transformed vector. Add the estimates along a word and apply the result to [eigenvectors](ZilberPink/YHSpectrum.lean). The trace bound follows from the characteristic polynomial, without assuming diagonalizability.

For integer traces, [bounded energy gives finitely many characters](ZilberPink/YFFinite.lean). The proof tests words of length at most $2r^2$. A [finite orbit criterion](ZilberPink/YFUniform.lean) allows a separate realizing representation for each transported character. This criterion transfers the question of finiteness to the existence of a common energy bound.

For the converse estimate let the trace pairing on the span of the matrices be nondegenerate. [Semisimplicity suffices](ZilberPink/RepresentationTrace.lean). If the image is infinite, [the reciprocal bound](ZilberPink/YFPositive.lean) is

$$
E_c>0,\qquad E_c^{-1}\le
\left(\frac{((2r+1)^{r^2}+r^2)\,C(q,t)}{\log(2+r)-\log(1+r)}\right)^2.
$$

Indeed, at most $r^2$ [short tests](ZilberPink/YFSample.lean) distinguish image matrices by traces of products. Each test has length at most $r^2$. If all these product traces were in $[-r,r]$, the number of distinguishable matrices would be at most $(2r+1)^{r^2}$. The [growth of word balls](ZilberPink/YFBall.lean) gives [a contradiction at the claimed length](ZilberPink/YFLarge.lean). A finite image has a [constant invariant metric](ZilberPink/YFInvariant.lean). This proves [zero energy if and only if the image is finite](ZilberPink/YFZero.lean) for semisimple representations with integer traces.

## Comparison with the manuscript

In the Gram matrix coordinates, an infinitesimal Hermitian generator $X$ changes the matrix at the identity by $2X$ up to sign. The square gives a factor four. The manuscript also includes a factor $1/4$ in the Dirichlet integral. [`wholeValues`](ZilberPink/YFWhole.lean) therefore divides the integral of the displayed density by sixteen. It requires integrability of that density on the entire base. When the class is nonempty, Lean proves $E_c/16\le\inf\operatorname{wholeValues}$. The comparison uses the explicit matrix convention. A Riemannian identification with the homogeneous space and the general existence of a finite-energy metric for quasi-unipotent peripheral data are still needed.

The manuscript admits locally Sobolev competitors. A bound from below for the differentiable infimum alone would leave a gap. Lean also proves the estimates for a [scalar relaxation](ZilberPink/YWInfimum.lean). Here one uses an equivariant real function of the sheet and the vector, with the scaling law of a log norm. Its restrictions for each nonzero vector must be integrable on all lifted closed disks. An upper bound $e\ge0$ is admissible if on every lifted disk above the compact region and for each such vector there are [local scalar approximants](ZilberPink/YWVariation.lean). They are continuously differentiable or Lipschitz, converge in mean, and have Dirichlet integrals with upper limit at most $e$. No equivariance is required of these approximants. Let $E_s$ be the infimum of the admissible bounds.

* [Differentiable competitors](ZilberPink/YWSmooth.lean) give $0\le E_s\le E_c$. A [marking change](ZilberPink/YWMarking.lean) preserves the relaxed infimum for semisimple characters.
* The [trace bound](ZilberPink/YWInfimum.lean), [bounded-character finiteness](ZilberPink/YWSize.lean), [reciprocal bound and zero criterion](ZilberPink/YWGap.lean) hold with $E_s$ in place of $E_c$.
* [`low_energy_unique`](ZilberPink/YWSize.lean) compares two integral characters of rank $r$ congruent modulo $2^m$. If both satisfy $E_s\le e$ and $\log(1+r)+2r^2 C(q,t)\sqrt e<(m-1)\log 2$, the characters are equal.

To apply this to the Sobolev infimum $E$ one needs $E_s\le 16E$. The local Sobolev chain rule for log norms and the scalar approximation step for actual sections are open in Lean. Subharmonicity of the negative reciprocal has not been proved for any of these infima. The relaxed infimum could be strictly smaller.

## The fundamental group and a variation on the punctured line

The marked cover in the fiber estimates can be constructed from the plane and its punctures alone. For a path-connected space with a [basis of simply connected open sets](ZilberPink/YPRegion.lean), take [homotopy classes of paths from the base point](ZilberPink/YPTopology.lean) with neighborhoods given by extensions within an open set around the endpoint. The endpoint map is [a covering map](ZilberPink/YPCovering.lean). [Truncation of paths](ZilberPink/YPLift.lean) gives lifts and path connectedness of the total space. [The total space is simply connected](ZilberPink/YPUniversal.lean). A based loop acts by prefixing it to the path. This is a right action for Mathlib's multiplication convention. The action is free and transitive on each fiber, and at the distinguished point it agrees with covering monodromy. [Every deck transformation](ZilberPink/YPBasepoint.lean) arises uniquely this way.

[`PathCover.puncturedCover`](ZilberPink/YPPlane.lean) specializes this construction to $\mathbb C\setminus P$ and its fundamental group at any chosen point $w$. For $P\ne\varnothing$, [`short_traces` and `finite_characters`](ZilberPink/YPTrace.lean) give the marked estimates directly for this group. [Changing the base point along a path](ZilberPink/YPEnergy.lean) and transporting the representation by Mathlib's induced group isomorphism preserves the compact energy at a fixed scale and the set of energy values over the entire punctured plane.

The [ordinary punctured plane](ZilberPink/YPLine.lean) is homeomorphic to the classical points of the affine algebraic model. For a variation on this model, the [fundamental group representation](ZilberPink/YPMonodromy.lean) comes from lattice transport. Its image is exactly the group of loop matrices and its trace is integral. At any allowed scale, [`AffineLine.energy_zero_iff_period`](ZilberPink/YPVariation.lean) identifies vanishing of compact energy with zero period rank on the whole curve. Otherwise [`period_energy_gap`](ZilberPink/YPVariation.lean) gives a quantitative positive lower bound. This argument uses trace separation and the [fixed part theorem](ZilberPink/NFFinite.lean). [`Variation.wholeValues_zero_iff_period`](ZilberPink/YPVariation.lean) also characterizes zero period rank by nonemptiness of the class with integrable density and vanishing of the whole-energy infimum. In the positive-rank case, existence of a metric with integrable density is a separate question.

## Parameter estimates

The [disk Poincaré estimate](ZilberPink/YDLipschitz.lean) bounds the mean
absolute deviation of a Lipschitz function by eight times the square root
of its Dirichlet integral. For [adjacent disks](ZilberPink/YDAdjacent.lean)
the difference of the means is at most 128 times the sum of the two square
roots, provided the functions agree on the inscribed overlap disk.
The [subdivision](ZilberPink/YDArclength.lean) uses at most three times
the integral of speed divided by radius, plus two disks. The
[lifts](ZilberPink/YDLiftedPath.lean) agree on entire overlaps.
There are estimates for [radii proportional to distance](ZilberPink/YDAvoiding.lean),
[a separating rotation](ZilberPink/YDRotation.lean) and
[reciprocal distance along segments](ZilberPink/YDReciprocal.lean).

On an open plane domain, [smooth approximation](ZilberPink/YDSquaredConvergence.lean)
with common compact support extends [integration by parts](ZilberPink/YDWeak.lean)
to Lipschitz tests. Positive weak Laplacians have a
[measure representation](ZilberPink/YDPositive.lean).
[Weak.flux_of_pointwise_limit](ZilberPink/YDLimit.lean) applies to
positive measurable energies converging pointwise to a positive locally
Lipschitz energy. The negative reciprocals of the approximants must be
twice continuously differentiable with [nonnegative Laplacian](ZilberPink/YDClassical.lean).
The limit satisfies the
[measure inequality](ZilberPink/YDDistribution.lean)
$\Delta(E/(1+E))\ge 2E(1+E)^{-3}|\nabla\log E|^2\,dx\,dy$.
The same conclusion follows from the
[second variation inequality](ZilberPink/YDVariationLimit.lean)
$2|\nabla E_n|^2 \le E_n\Delta E_n$ for positive $C^2$ approximants.
The [radial cutoff](ZilberPink/YDRadialCutoff.lean) costs at most
$2\pi/T$ per disk under the cusp metric bound. The
[log-energy cutoff](ZilberPink/YDEnergyCutoff.lean) has an absolute derivative bound.

[PathDisks.planar_subarc](ZilberPink/YDSubarc.lean) supplies the measured
chain and upper cutoff estimate in one planar domain under the stated
support, gradient, area, cutoff and path bounds.
[PathDisks.chain_of_subarc](ZilberPink/YDMeasured.lean) on a general
covering assumes the global flux and cutoff estimates, local Lipschitz
and plateau conditions, and comparison of chart and surface Dirichlet
integrals. Constructing the minimizing energies and verifying the
analytic and geometric inputs on the character covers remain open.

## Conditional lifting

[`fiber_estimates`](ZilberPink/YWFamily.lean) supplies the fiber alphabet, generation and size estimates in [`FamilyData`](ZilberPink/Energy/Family.lean) once the marked configuration and scalar energies have the indicated bounds. The base data, degree estimate, actual transported energy paths and their measured chains remain separate premises. [`eventual_variable_lifting`](ZilberPink/YWPrecision.lean) allows the initial energy and its reciprocal to grow polynomially in the subpower scale. Under these bounds and the family hypotheses the integral and reduced stabilizers coincide eventually, and the orbits are finite with the same cardinality.

The manuscript compares its analytic argument with the work of Kim, Wan and Zhang on closed surfaces. It uses Słodkowski’s extension theorem for holomorphic motions for the disk Lipschitz estimate. See the [references and review](../REVIEW.md). Neither analytic theorem is assumed as a Lean axiom. The disk argument for short traces above is independent of the variation formula.
