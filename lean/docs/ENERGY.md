# Energy and integral characters on a punctured line

The [manuscript, §3](../../main.tex) uses positivity, short traces, variation of the minimum and a mass estimate to lift characters. Lean proves [the weak sign for $-1/E$](#the-reciprocal-sign-for-the-whole-energy-infimum) by a discrete comparison of trial metrics. The [stabilizer theorem](../ZilberPink/CharacterPositiveIndex.lean) has no analytic sign or harmonic existence hypothesis. For [nearby Hodge characters](#weil-energy-on-marked-punctured-planes), the initial energy bound is now automatic. The arithmetic application still requires degree and configuration bounds.

## Marked fiber

Let $P$ be a nonempty set of $q$ finite punctures. Fix a base point in $\mathbb C\setminus P$ and a point above it on a connected regular covering. In [the hypotheses](../ZilberPink/YXConclusion.lean) the group $F$ acts freely on the right and transitively in each fiber. Assume the punctures and the base point have absolute values at most $e^t$ and pairwise distances at least $e^{-t}$, for $t\ge0$. There [always exists](../ZilberPink/YFFinite.lean) such a $t$. The pole of the affine chart accounts for the puncture at infinity.

For a rank $r$ complex matrix representation $\rho$ of $F$, a [metric](../ZilberPink/YHCover.lean) is a positive Hermitian matrix function $H$ with continuously differentiable local forms in flat coordinates and

$$
H(xg) = \rho(g)^* H(x)\rho(g).
$$

Lean constructs [at least one such metric](../ZilberPink/YXExist.lean) for every representation. Put $\epsilon=e^{-t}/(32(q+2)^2)$ and $R=e^t+\epsilon$. The [compact region](../ZilberPink/YXCore.lean) has $|z|\le 4R$ and $|z-a|\ge\epsilon/2$ for every $a\in P$. Write $E_c$ for the infimum over metrics on the entire cover of the integral over this region of

$$
\sum_{b=x,y}\operatorname{Re}\operatorname{tr}\big(H^{-1}H_b H^{-1}H_b^*\big).
$$

This [density descends](../ZilberPink/YHBase.lean) and [is integrable on compact sets](../ZilberPink/YXCompact.lean). A [change of marking](../ZilberPink/YFMarking.lean) preserves it. Two semisimple representations with the same character give identical sets of densities.

## Short traces and positive energy

There is a [generating set](../ZilberPink/YXGenerators.lean) of at most $2q$ elements, independent of the representation and the rank. For any product $g$ of $n$ letters from this set and its inverses, [`short_traces`](../ZilberPink/YXConclusion.lean) gives

$$
\log(1+|\operatorname{tr}\rho(g)|)\le
\log(1+r)+nC(q,t)\sqrt{E_c},
\qquad C(q,t)=1536\cdot600000\,q(1+t+\log(q+1)).
$$

The proof uses the following route through §3.2.

1. [Rotate](../ZilberPink/YXRotate.lean) to separate the projections of the punctures. Take sections on the two open sets obtained by cutting along opposite rays. Their transition labels [generate](../ZilberPink/YXConnected.lean) by connectedness and are [sampled by a finite set](../ZilberPink/YXFinite.lean). For each label six straight segments suffice.
2. The square of the gradient of the [logarithmic norm](../ZilberPink/YHNorm.lean) of a fixed nonzero vector is bounded by the density. Adjacent disks along the lifted segments give bounds on the change of its mean. The [number of disks](../ZilberPink/YXCost.lean) grows at most linearly in $1+t$ for fixed $q$.
3. [Equivariance](../ZilberPink/YWGrowth.lean) makes the final average agree with the initial one for a transformed vector. Add the estimates along a word and apply the result to [eigenvectors](../ZilberPink/YHSpectrum.lean). The trace bound follows from the characteristic polynomial, without assuming diagonalizability.

For integer traces, [bounded energy gives finitely many characters](../ZilberPink/YFFinite.lean). The proof tests words of length at most $2r^2$. A [finite orbit criterion](../ZilberPink/YFUniform.lean) allows a separate realizing representation for each transported character. This criterion transfers the question of finiteness to the existence of a common energy bound.

For the converse estimate let the trace pairing on the span of the matrices be nondegenerate. [Semisimplicity suffices](../ZilberPink/RepresentationTrace.lean). If the image is infinite, [the reciprocal bound](../ZilberPink/YFPositive.lean) is

$$
E_c>0,\qquad E_c^{-1}\le
\left(\frac{((2r+1)^{r^2}+r^2)\,C(q,t)}{\log(2+r)-\log(1+r)}\right)^2.
$$

Indeed, at most $r^2$ [short tests](../ZilberPink/YFSample.lean) distinguish image matrices by traces of products. Each test has length at most $r^2$. If all these product traces were in $[-r,r]$, the number of distinguishable matrices would be at most $(2r+1)^{r^2}$. The [growth of word balls](../ZilberPink/YFBall.lean) gives [a contradiction at the claimed length](../ZilberPink/YFLarge.lean). A finite image has a [constant invariant metric](../ZilberPink/YFInvariant.lean). This proves [zero energy if and only if the image is finite](../ZilberPink/YFZero.lean) for semisimple representations with integer traces.

## Comparison with the manuscript

In the Gram matrix coordinates, an infinitesimal Hermitian generator $X$ changes the matrix at the identity by $2X$ up to sign. The square gives a factor four. The manuscript also includes a factor $1/4$ in the Dirichlet integral. [`wholeValues`](../ZilberPink/YFWhole.lean) therefore divides the integral of the displayed density by sixteen. It requires integrability of that density on the entire base. When the class is nonempty, Lean proves $E_c/16\le\inf\operatorname{wholeValues}$. The comparison uses the explicit matrix convention. Identifying this matrix formula with the Riemannian energy for all competitors allowed in the manuscript remains open.

The manuscript admits locally Sobolev competitors. A bound from below for the differentiable infimum alone would leave a gap. Lean also proves the estimates for a [scalar relaxation](../ZilberPink/YWInfimum.lean). Here one uses an equivariant real function of the sheet and the vector, with the scaling law of a log norm. Its restrictions for each nonzero vector must be integrable on all lifted closed disks. An upper bound $e\ge0$ is admissible if on every lifted disk above the compact region and for each such vector there are [local scalar approximants](../ZilberPink/YWVariation.lean). They are continuously differentiable or Lipschitz, converge in mean, and have Dirichlet integrals with upper limit at most $e$. No equivariance is required of these approximants. Let $E_s$ be the infimum of the admissible bounds.

* [Differentiable competitors](../ZilberPink/YWSmooth.lean) give $0\le E_s\le E_c$. A [marking change](../ZilberPink/YWMarking.lean) preserves the relaxed infimum for semisimple characters.
* The [trace bound](../ZilberPink/YWInfimum.lean), [bounded-character finiteness](../ZilberPink/YWSize.lean), [reciprocal bound and zero criterion](../ZilberPink/YWGap.lean) hold with $E_s$ in place of $E_c$.
* [`low_energy_unique`](../ZilberPink/YWSize.lean) compares two integral characters of rank $r$ congruent modulo $2^m$. If both satisfy $E_s\le e$ and $\log(1+r)+2r^2 C(q,t)\sqrt e<(m-1)\log 2$, the characters are equal.

To apply this to the Sobolev infimum $E$ one needs $E_s\le 16E$. The local Sobolev chain rule for log norms and the scalar approximation step for actual sections are open in Lean. Subharmonicity of the negative reciprocal has not been proved for any of these infima. The relaxed infimum could be strictly smaller.

## The fundamental group and a variation on the punctured line

The marked cover in the fiber estimates can be constructed from the plane and its punctures alone. For a path-connected space with a [basis of simply connected open sets](../ZilberPink/YPRegion.lean), take [homotopy classes of paths from the base point](../ZilberPink/YPTopology.lean) with neighborhoods given by extensions within an open set around the endpoint. The endpoint map is [a covering map](../ZilberPink/YPCovering.lean). [Truncation of paths](../ZilberPink/YPLift.lean) gives lifts and path connectedness of the total space. [The total space is simply connected](../ZilberPink/YPUniversal.lean). A based loop acts by prefixing it to the path. This is a right action for Mathlib's multiplication convention. The action is free and transitive on each fiber, and at the distinguished point it agrees with covering monodromy. [Every deck transformation](../ZilberPink/YPBasepoint.lean) arises uniquely this way.

[`PathCover.puncturedCover`](../ZilberPink/YPPlane.lean) specializes this construction to $\mathbb C\setminus P$ and its fundamental group at any chosen point $w$. For $P\ne\varnothing$, [`short_traces` and `finite_characters`](../ZilberPink/YPTrace.lean) give the marked estimates directly for this group. [Changing the base point along a path](../ZilberPink/YPEnergy.lean) and transporting the representation by Mathlib's induced group isomorphism preserves the compact energy at a fixed scale and the set of energy values over the entire punctured plane.

The [ordinary punctured plane](../ZilberPink/YPLine.lean) is homeomorphic to the classical points of the affine algebraic model. For a variation on this model, the [fundamental group representation](../ZilberPink/YPMonodromy.lean) comes from lattice transport. Its image is exactly the group of loop matrices and its trace is integral. At any allowed scale, [`AffineLine.energy_zero_iff_period`](../ZilberPink/YPVariation.lean) identifies vanishing of compact energy with zero period rank on the whole curve. Otherwise [`period_energy_gap`](../ZilberPink/YPVariation.lean) gives a quantitative positive lower bound. This argument uses trace separation and the [fixed part theorem](../ZilberPink/NFFinite.lean). [`Variation.wholeValues_zero_iff_period`](../ZilberPink/YPVariation.lean) also characterizes zero period rank by nonemptiness of the class with integrable density and vanishing of the whole-energy infimum. [The end construction](../ZilberPink/ZKLine.lean) supplies that nonemptiness for every integral variation on this model. [The whole-line theorem](../ZilberPink/ZKWhole.lean) therefore proves the vanishing criterion and the quantitative gap for the infimum over the entire line, with $16E$ in place of $E_c$. The vanishing criterion includes the [case of no finite punctures](../ZilberPink/ZKPlane.lean).

## An integrable metric at every end

[Finite-energy existence](../ZilberPink/ZCFiniteEnergy.lean) for a complex representation uses one quasi-unipotent circular turn near each puncture, including infinity. The [local monodromy theorem](MONODROMY.md) supplies such turns for a variation. The construction below works without assuming semisimplicity.

For the matrix $A$ of a turn take $m,n>0$ with $N=A^m-I$ and $N^n=0$. Put $d=|z-p|$ in the affine coordinate, taking $p=0$ near infinity, and $s=\sqrt{1+(\log d)^2}$. Use the [matrices](../ZilberPink/ZCModel.lean)

$$
D=\sum_{j=0}^{m-1}(A^j)^* A^j,\qquad D(v)=D+v(A^*DA-D),
$$

$$
H(s,v)=\sum_{k=0}^{n-1}s^{2k}(N^k)^*D(v)N^k.
$$

The [angular cutoff](../ZilberPink/ZEAngle.lean) takes values in $[0,1]$. The two boundary metrics match under the prescribed turn. The difference $A^*DA-D=N^*+N+N^*N$ telescopes. In a marking $Q$ with $Q^*HQ=I$, the matrices $s^k N^k Q$ are [uniformly bounded](../ZilberPink/ZCBound.lean). Multiplying each derivative by $d\cdot s$ and changing marking gives a [polynomial expression](../ZilberPink/ZCNormalized.lean) in bounded matrices and bounded scalars. The last term uses $N^n=0$.

The [density estimate](../ZilberPink/ZCEstimate.lean) is $C/(d^2 s^2)$. Its [radial integral](../ZilberPink/ZCRadial.lean) is finite, since the substitution $x=\log d$ leaves the integrand $1/(1+x^2)$. [Gluing](../ZilberPink/ZCAssemble.lean) to any continuously differentiable metric on the compact region completes the construction. This gives another proof of the existence step for differentiable metrics in §3.1. It does not approximate an arbitrary Sobolev competitor with prescribed boundary values.

[Bounded whole-line energy](../ZilberPink/ZKCharacters.lean) gives finiteness and separation by sufficiently precise dyadic congruences for integral characters admitting such peripheral data. [Fixed-base finiteness for variations](MONODROMY.md) dispenses with an energy bound, but requires actual variations on that base.

## Parameter estimates

The [disk Poincaré estimate](../ZilberPink/YDLipschitz.lean) bounds the mean
absolute deviation of a Lipschitz function by eight times the square root
of its Dirichlet integral. For [adjacent disks](../ZilberPink/YDAdjacent.lean)
the difference of the means is at most 128 times the sum of the two square
roots, provided the functions agree on the inscribed overlap disk.
The [subdivision](../ZilberPink/YDArclength.lean) uses at most three times
the integral of speed divided by radius, plus two disks. The
[lifts](../ZilberPink/YDLiftedPath.lean) agree on entire overlaps.
There are estimates for [radii proportional to distance](../ZilberPink/YDAvoiding.lean),
[a separating rotation](../ZilberPink/YDRotation.lean) and
[reciprocal distance along segments](../ZilberPink/YDReciprocal.lean).

On an open plane domain, [smooth approximation](../ZilberPink/YDSquaredConvergence.lean)
with common compact support extends [integration by parts](../ZilberPink/YDWeak.lean)
to Lipschitz tests. Positive weak Laplacians have a
[measure representation](../ZilberPink/YDPositive.lean).
[Weak.flux_of_pointwise_limit](../ZilberPink/YDLimit.lean) applies to
positive measurable energies converging pointwise to a positive locally
Lipschitz energy. The negative reciprocals of the approximants must be
twice continuously differentiable with [nonnegative Laplacian](../ZilberPink/YDClassical.lean).
The limit satisfies the
[measure inequality](../ZilberPink/YDDistribution.lean)
$\Delta(E/(1+E))\ge 2E(1+E)^{-3}|\nabla\log E|^2\,dx\,dy$.
The same conclusion follows from the
[second variation inequality](../ZilberPink/YDVariationLimit.lean)
$2|\nabla E_n|^2 \le E_n\Delta E_n$ for positive $C^2$ approximants.
The [radial cutoff](../ZilberPink/YDRadialCutoff.lean) costs at most
$2\pi/T$ per disk under the cusp metric bound. The
[log-energy cutoff](../ZilberPink/YDEnergyCutoff.lean) has an absolute derivative bound.

[PathDisks.planar_subarc](../ZilberPink/YDSubarc.lean) supplies the measured
chain and upper cutoff estimate in one planar domain under the stated
support, gradient, area, cutoff and path bounds.
[PathDisks.chain_of_subarc](../ZilberPink/YDMeasured.lean) on a general
covering assumes the global flux and cutoff estimates, local Lipschitz
and plateau conditions, and comparison of chart and surface Dirichlet
integrals. The [specialization to character covers](#the-character-cover-and-its-reduction) supplies the chain and the cutoff.

## Energy under motion of a punctured plane in §3.1

Write $E_X=\inf\,\texttt{wholeValues}\,X\,\rho$, with the normalization
by 16 and the [continuously differentiable equivariant metrics of
integrable density](../ZilberPink/YFWhole.lean). A [marked map](../ZilberPink/ZVMap.lean)
is a $C^1$ bijection of the open planar bases with a continuous
equivariant lift. A [marked motion](../ZilberPink/ZVMotion.lean) gives such
maps in both directions, inverse on the bases. If the reference class
is nonempty and $\|D f\|^2\le K |\det D f|$ everywhere there for $K>0$,
the target class is nonempty and $E_X\le K E_Y$, $E_Y\le K E_X$.
This follows by [pulling back the density](../ZilberPink/ZVDensity.lean),
changing variables and [bounding the inverse dilatation](../ZilberPink/ZVDilatation.lean).
Positive energies satisfy $|\log E_Y-\log E_X|\le\log K$. Zero energy
persists. The [exact integral in the original coordinates](../ZilberPink/ZVFunctional.lean)
uses the two columns of the adjugate of $D f$. These comparisons do
not require a minimizing metric.

[Local Lipschitz continuity](../ZilberPink/ZVLocal.lean) follows for a motion
that starts at the identity, fixes the complement of one compact set
and is jointly $C^2$ near that set at the initial parameter. On a
neighborhood where the spatial derivatives are within $1/16$ of the identity
and vary with Lipschitz constant $L$ uniformly in space,
[the constants](../ZilberPink/ZVParameter.lean) are $36 E_X L$ for energy
and $18 L$ for log energy when $E_X>0$.

For finitely many distinct points, [disjoint smooth cutoffs](../ZilberPink/ZVPunctures.lean)
give [local plane diffeomorphisms](../ZilberPink/ZVConfiguration.lean)
that translate on smaller disks, fix a neighborhood of infinity and
depend holomorphically on the point positions at each fixed spatial
point. [The Beltrami coefficient after recentering](../ZilberPink/ZVRecenter.lean)
is holomorphic in these parameters and vanishes at the new center.
[The local estimate](../ZilberPink/ZVWhole.lean) applies to the
cover with moved projection. [Transport to the based path cover](../ZilberPink/ZVTransport.lean)
preserves the entire set of competitor energies for the induced
representation of the new fundamental group.
[AffineLine.exists_lipschitz_motion](../ZilberPink/ZVLine.lean)
applies this to the actual loop representation of any variation on
the original punctured line. It includes nonemptiness and distinguishes
zero and positive energy by the original period rank.

[The Beltrami bound](../ZilberPink/ZVGradient.lean) gives
$K=(1+t)/(1-t)$ for a motion with
$|\partial_{\bar z} f|\le t |\partial_z f|$, $0\le t<1$.
[On parameter covers](../ZilberPink/ZVAtlas.lean), agreement with these
infima as germs and smooth local motions imply local Lipschitz continuity.
For a prescribed nonnegative density $b$, a separate sufficient condition
for $\|d\log E\|\le b$ is that, at each center $a$ and for every
$R>b(a)/2$, nearby points $s$ admit marked motions with Beltrami
bound $R|s-a|$. This requires positive energies.

The elementary bump construction gives a local Lipschitz constant depending on the configuration. Below we obtain a polynomial bound independent of the configuration for the logarithmic derivative. We do not prove the sharp metric inequality of [the manuscript](../../main.tex) based on Słodkowski's theorem. The second variation inequality and the family of marked characters require separate arguments.

### Disk derivatives and transport of the marking

For every holomorphic $f$ on the unit disk omitting $0$ and $1$, [Schottky](../ZilberPink/Schottky.lean) proves

$$|f'(0)|\le16000|f(0)|(1+|\log |f(0)||).$$

The proof [lifts](../ZilberPink/SchottkyLift.lean) the logarithm divided by $2\pi i$ through the hyperbolic cosine. The lifted map omits values [within distance ten](../ZilberPink/SchottkyOmit.lean) of every complex number. [SchottkyGrowth](../ZilberPink/SchottkyGrowth.lean) bounds its derivative using Schwarz's estimate on a holomorphic square root. Applying the result to a ratio of moving puncture differences [compares two secants](../ZilberPink/SchottkySecant.lean) of their velocities. [SchottkyMotion](../ZilberPink/SchottkyMotion.lean) compares even disjoint pairs by joining them with an edge of controlled length. The velocity is divided by $320000$ in the consistency condition.

[MarkingHomotopy](../ZilberPink/MarkingHomotopy.lean) transports a supplied equivariant marking to an alternative smooth plane diffeomorphism. The original and new plane maps must agree off the domain, and their real derivatives must differ from the identity by at most $1/16$ everywhere in operator norm. [MarkingHomotopyEnergy](../ZilberPink/MarkingHomotopyEnergy.lean) proves equality of the sets of energies on the two transported coverings under the same bounds and agreement, assuming only differentiability of the plane homeomorphisms. This uses continuous lifts of a straight homotopy, with equivariance from uniqueness of path lifts.

### A smooth infinitesimal extension

Here is how the proof avoids a loss proportional to the inverse separation of two moving punctures. At a point $x$ distinct from all sites $p_i$, put $r_i=|x-p_i|$, $R^2=(\sum_i r_i^{-2})^{-1}$ and $w_i=R^2/r_i^2$. Clearing denominators [extends the weights smoothly](../ZilberPink/MotionWeights.lean) across the sites. For each ordered pair $i\ne j$ use the secant of the normalized velocity $u$, and put
$$
B_{ij}=\frac{r_i^2+r_j^2}{R\,|p_i-p_j|}.
$$
For each real component $s_{ij}$ of the secants, use the smooth estimate
$$
-\log\left(e^{-\sum|s_{ij}|}+\sum B_{ij}^{-2} e^{-s_{ij}}\right).
$$
The Schottky comparison [controls the error](../ZilberPink/MotionApprox.lean) for each pair. The derivative of the estimate has norm at most $6/R$. Combine the two components into $S$ and take the [velocity field](../ZilberPink/MotionField.lean)
$$
W(x)=\sum_i w_i(x)\big(u_i+S(x)(x-p_i)\big).
$$
Subtract the fit of a nearest puncture when differentiating the weights. The identity $w_i r_i^2=R^2$ [cancels the small-distance factors](../ZilberPink/MotionDifferential.lean). The resulting bound on $dW-S$ is polynomial in the number of sites. The size of $S$ itself is bounded for a fixed configuration. A [smooth correction with vanishing parameter derivative](../ZilberPink/MotionCorrection.lean) gives the exact displacements. Thus [small plane diffeomorphisms](../ZilberPink/MotionHomeomorph.lean) realize the motion with controlled dilatation.

### Test disks and cusp area

For $n\ge 1$ finite planar punctures $P$, choose $0<\varepsilon\le R$ with $3\varepsilon$ at most the distance between any two distinct punctures and $|p|\le R/2$ for every $p\in P$. Such scales always exist. Write $d$ for the distance from $x$ to the nearest puncture. [MotionCuspScale](../ZilberPink/MotionCuspScale.lean) takes the reciprocal of the largest of $d$, $2d\log(\varepsilon/d)$ and $2|x|\log(|x|/R)$. The reciprocal is zero at a puncture. [MotionCusp](../ZilberPink/MotionCusp.lean) bounds the integral of its square on the plane by $400(1+\log(R/\varepsilon))(n+1)$.

[MotionCuspGaps](../ZilberPink/MotionCuspGaps.lean) also takes the maximum over $p\in P$ of

$$|x-p|\min_{q\in P}|\log |x-p|-\log |q-p||,$$

with $\log 0=0$ in this formula. Let $\rho$ be the reciprocal of the enlarged speed, again zero on $P$. It is measurable and positive and continuous off $P$. At each $x\notin P$ a [holomorphic disk](../ZilberPink/MotionCuspAnnulus.lean) in the complement has center $x$ and derivative of magnitude $1/\rho(x)$ at zero. [MotionCuspUniform](../ZilberPink/MotionCuspUniform.lean) proves $\int_{\mathbb C}\rho^2\le160n^2$ by summing integrable profiles over ordered pairs of punctures. For every $T,K>0$ it gives a cutoff equal to one at depth up to $T$ and supported at depth up to $2T$, with variation in this larger region against $K\rho$ at most $2\pi K(n+1)/T$. The area bound is independent of separation. These are explicit estimates for the disk comparison and cutoff arguments of [§3](../../main.tex). No identification of $\rho$ with the hyperbolic metric or sharp extension theorem for holomorphic motions is asserted.

### Energy on a covering of the parameter plane

Let $q\ge1$ be the number of finite punctures on the moving line, and set
$$K(q)=1280000q\big(12+16(q^2+3)\big).$$
The [disk bound](../ZilberPink/MotionGradient.lean) applies to the energy infimum in the class of equivariant $C^1$ metrics of integrable density. At a parameter $a$ with positive energy it gives
$$
\|d\log E(a)\|\le K(q)/|T'(0)|
$$
for every holomorphic disk $T$ into the parameter domain with $T(0)=a$ and $T'(0)\ne0$. The differential is in the coordinate of the parameter atlas, at points of differentiability. [Local Lipschitz continuity](../ZilberPink/MotionAtlas.lean) makes the bound applicable almost everywhere. Branches of the punctures can permute around the parameter punctures. The [test disk lifts](../ZilberPink/MotionLift.lean) to single-valued branches with the specified central values. A marking includes the local covering spaces, their representations, nonempty energy classes, a motion close to the identity inducing the indicated marking and identification of the energy germ with the infima.

[For positive energies](../ZilberPink/MotionUniform.lean), the density $K(q)\rho$ with $\rho$ as above yields the required gradient and exponential cutoff estimates on a parameter plane with any nonempty finite puncture set. The area estimate after scaling is $160 K(q)^2 n^2$. These bounds assume the marked family. They leave the weak sign condition for $-1/E$, the arithmetic bound on the reduced degree and the lifted paths to be proved.

## Arbitrary planar coverings in §3.3

For a Hausdorff covering of an open subset of the plane, the projection
gives [local coordinates](../ZilberPink/YGCovering.lean). Compatible planar
measures [glue even on an uncountable atlas](../ZilberPink/YGArea.lean).
[Integration by parts](../ZilberPink/YGTesting.lean) holds for compactly
supported locally Lipschitz tests. For positive locally Lipschitz energy
$E$, [the weak sign condition for $-1/E$ or a pointwise limit of
measurable energies positive and $C^2$ on each chart and satisfying the second variation inequality](../ZilberPink/YGVariation.lean)
gives the Laplacian of $E/(1+E)$ and the [log-gradient lower bound](../ZilberPink/YGLower.lean)
on the support of each test.

[Projection of Euclidean area](../ZilberPink/YGCount.lean) weights each base
point by the number of lifts in the restricted set. Suppose the norm of
$d\log E$ is bounded almost everywhere on compact sets by a continuous
positive base density $\rho$. Finiteness of the fibers with $E\le 2A$
over a compact part of the base gives [compactness at threshold $A$](../ZilberPink/YGSublevel.lean).
A uniform bound $d$ for those fibers gives the [cutoff estimate](../ZilberPink/YGGeometric.lean)
from two base integrals. [Congruent small traces](../ZilberPink/YGLowFibers.lean)
or [scalar-energy bounds](../ZilberPink/YGScalarFibers.lean) give the count when
there are $d$ labels, equal labels imply congruence and the label and full
character together distinguish the lifts. In the scalar-energy version the
short-trace bound must be strictly below $(m-1)\log 2$.

[PathDisks.chain_on_covering](../ZilberPink/YGChain.lean) proves the measured
estimates on a lifted doubling subarc. It requires a bound on the integral of speed divided by
radius and disks on which the base cutoff is one and radius times $\rho$
is at most $(\log 2)/8$. [At the common depth and energy cutoff](../ZilberPink/YGEndpoint.lean)
the endpoint cannot reach twice the starting energy. If both endpoints
lie over the same finite sheet and there is at most one lift with energy
at most twice the cutoff, they coincide. The [exponential truncation](../ZilberPink/YGDepth.lean) supplies a
cutoff from cusp bounds at the finite punctures and infinity and an area
bound. [Disks of sufficiently small relative radius](../ZilberPink/YGAvoiding.lean)
satisfy the metric bound when $\rho$ is bounded by a constant times
reciprocal distance to the punctures.

### Short loops and equality of covering degrees

In [§3.3](../../main.tex), take a nonempty finite set of $n$ plane punctures and a base point. Assume $t\ge 0$, all $n+1$ points have modulus at most $\exp(t)$, and distinct points are at least $\exp(-t)$ apart. [EnergyPathWords](../ZilberPink/EnergyPathWords.lean) constructs walks for words in [the generators](../ZilberPink/YXConclusion.lean) and their inverses. [EnergyPath](../ZilberPink/EnergyPath.lean) lifts such a word of length $l$ to any covering from any prescribed lift of the base point. Its endpoint is given by the monodromy action. The cost for the disk chain is at most $1200000(M+1)nl(1+t+\log(n+1))$ for a nonnegative density whose product with distance to the nearest puncture is bounded by $M$. For the [cusp scale](../ZilberPink/EnergyPathDepth.lean) used in the energy test, the disks lie where the planar cutoff is one.

[EnergyPathDegree](../ZilberPink/EnergyPathDegree.lean) treats a continuous map between two coverings commuting with projection. The [reachable fiber](../ZilberPink/EnergyPathOrbit.lean) at a point consists of the points in the same fiber joined to it by a path. Assume the comparison reachable fiber is finite of size at most $d$, with $d\ge 1$. On the source take Euclidean area and a positive locally Lipschitz energy function satisfying the [weak flux estimate](../ZilberPink/YGWeakFlux.lean) and a logarithmic gradient bound by $M>0$ times the uniform cusp density. Write $E$ for the energy at the marked lift and $T$ for [the explicit cutoff depth](../ZilberPink/EnergyPathConstants.lean). Over the base region of depth $2T$, assume each source fiber has at most $d$ points of energy at most $2T$. Among points mapping to the comparison mark there must be at most one of energy at most $2T$. Then the two reachable fibers are finite and have equal cardinality. The proof uses [short stabilizer words](../ZilberPink/EnergyPathSchreier.lean), [the disk estimate](../ZilberPink/EnergyPathEndpoint.lean) and [surjectivity on reachable fibers](../ZilberPink/EnergyPathImage.lean).

For the gradient multiplier of a motion of $q$ points, [EnergyPathPolynomial](../ZilberPink/EnergyPathPolynomial.lean) bounds $T$ by $C(1+q)^{12}(1+n)^6 d^3(1+t)^2(1+4E)^3/E$ with one absolute $C>0$. The covering result requires the regularity, flux and separation properties stated above for the function being tested.

## The character cover and its reduction

The [fixed-precision result](../ZilberPink/CharacterCriterion.lean) and its [polynomial form](../ZilberPink/CharacterPrecision.lean) apply on a covering $B$ of a plane with $n>0$ points removed. Require the base fiber of this covering to be finite. The fiber over each point of $B$ is equipped with a different plane, with $q>0$ punctures and an ordinary marked point. See [Family](../ZilberPink/CharacterFamily.lean) and [Branches](../ZilberPink/CharacterBranches.lean). The mark depends continuously on the parameter. The punctures have local holomorphic labels and may be permuted. Punctures on different sheets of $B$ may coincide.

1. [Local diffeomorphisms](../ZilberPink/CharacterPatch.lean) identify pointed fibers, moving the punctures and the mark. A [homotopy](../ZilberPink/CharacterChangeCoherence.lean) makes their loop maps locally compatible on overlaps. Transport of trace functions gives a [covering](../ZilberPink/CharacterCover.lean). Restrict to the [path component](../ZilberPink/CharacterConnected.lean) of the initial character. Reduction of all trace values modulo $2^m$ is a continuous surjection onto the component of the reduced character.
2. For a [variation of positive period dimension](../ZilberPink/CharacterVariation.lean) on the initial plane, the character is the trace of both a semisimple complex representation and an [integral representation](../ZilberPink/CharacterIntegral.lean). Its energy is positive. [Trace comparison](../ZilberPink/CharacterRealization.lean) makes the energy independent of the semisimple representative. [Propagation](../ZilberPink/CharacterSystem.lean) extends these energy properties throughout the component. This step needs no extension of the Hodge filtration.
3. The reduced covering has [finite degree](../ZilberPink/CharacterFiniteReduction.lean) over the punctured parameter plane at each fixed modulus. On a path-connected $B$ the [degree formula](../ZilberPink/CharacterProduct.lean) multiplies the initial cover degree by the size of the reduced orbit above the mark. Fixed-modulus finiteness gives no subpower bound.
4. [Local regularity](../ZilberPink/CharacterMarkings.lean) and the [gradient estimate](../ZilberPink/CharacterGradient.lean) hold for the character energy. The test disk [lifts to one parameter sheet](../ZilberPink/CharacterDisk.lean) before its punctures are labeled. Separation of low-energy characters [bounds the low-energy fibers](../ZilberPink/CharacterCount.lean). The degree argument above now requires just the flux estimate, a reduced degree bound and the stated short-trace precision.
5. Lean proves [ReciprocalSign](../ZilberPink/DirichletIterationSign.lean) on the full character cover for holomorphic puncture branches and a positive character. With the numerical bounds below, [stabilizer_of_positive_variation](../ZilberPink/CharacterPositiveIndex.lean) proves finite equal degrees, a homeomorphism given by reduction and identical stabilizers in the fundamental group of $B$.

Write $r$ for the rank, $t$ for the logarithmic size and gap bound on the marked parameter plane, $d$ for any bound on the degree of the reduced covering, and $E_0>0$ for the initial energy. Require

$$K \ge \max\{1+r,1+q,1+n,1+t,d,1+4E_0,1/E_0\}.$$

At every depth $L\ge 0$ the logarithmic size and gap bound on the marked fiber must be at most $K(1+L)$ on the whole truncation and above the projected mark. [UniformAt](../ZilberPink/CharacterPrecision.lean) gives the criterion for all such data at once. There is an absolute constant $C>0$ such that $m>C K^{58}$ suffices. Here $m$ is the exponent of 2. [The calculation](../ZilberPink/CharacterThreshold.lean) uses a depth bound of order $K^{27}$ and a coarse trace bound quadratic in depth. It gives eventual lifting whenever $m\to\infty$ and $\log K=o(\log m)$. This bound allows the family and rank to vary.

When the initial period dimension is zero, [stabilizer_of_zero](../ZilberPink/CharacterZero.lean) needs just $2^m>2r$. Finite monodromy bounds each absolute trace by $r$. This case uses no energy or growth condition.

The [equation test](../ZilberPink/ParameterMarked.lean) covers every marked fiber coordinate and every inverse difference of distinct coordinates. It suffices to use plane equations of bidegrees at most $s$ with embedded coefficients of modulus at most $\exp(A)$ and leading scalar of modulus at least $\exp(-A)$. All roots of the leading coefficient in the parameter variable must have been removed. For $A\ge 0$ one can use any $K\ge 2(A+s(1+t+64(n+2)^2))$ for the configuration bound. [Polynomial factorization](../ZilberPink/ParameterPolynomial.lean) and a [root estimate](../ZilberPink/ParameterEquation.lean) prove the test. Producing such equations with adequate arithmetic bounds is a separate question.

## Stationary families on compact truncations

### Variation on compact truncations

For the calculation in [§3.1](../../main.tex), [Dirichlet.Family](../ZilberPink/DirichletFamily.lean) uses a compact subset of the plane with frontier of area zero. The local metric representatives are positive Hermitian matrices smooth in a neighborhood of each point, including the boundary, with constant invertible changes of frame on overlaps. The boundary metric is independent of the parameter in each fixed frame. At the central parameter the Beltrami coefficient vanishes and the metric satisfies the interior harmonic map equation. The coefficient is smooth and holomorphic in the parameter. [Local energy minimality](../ZilberPink/DirichletMinimum.lean) implies the field equation by testing congruence with matrices of the form $1+s b A$, with $b$ a compactly supported scalar bump and $A$ an arbitrary constant matrix.

The doubled Wirtinger directions $T=2\partial_t$ and $Z=2\partial_z$ give the [normalization](../ZilberPink/DirichletCartan.lean) by the sum of the two real squared speeds. Write $X_v=H^{-1}vH$ and $\nabla_v F=vF+[X_v,F]/2$. The [curvature](../ZilberPink/DirichletConnection.lean) in these matrix coordinates acts by $-[[X_u,X_v],F]/4$. The [first and second variation identities](../ZilberPink/DirichletVariation.lean) at the center are

$$
TE=-\int (T\mu)\operatorname{tr}(X_Z^2),\qquad
\Delta E=\int 2\operatorname{tr}(S^\dagger S)+\tfrac12\operatorname{tr}(BB^\dagger),
$$

where $S=\nabla_{\bar Z} X_T-(T\mu)X_Z$, $B=[X_T,X_Z]$ and $\dagger$ denotes the metric adjoint. The proof differentiates the density and [integrates its divergence terms](../ZilberPink/DirichletBoundary.lean). It uses stationarity at the center only. For $E>0$ the result is $2|\nabla E|^2\le E\Delta E$.

[A smooth centered motion](../ZilberPink/DirichletMoving.lean) holomorphic in the parameter supplies the coefficient, a positive Jacobian and injectivity on the compact set near the center. The [change of variables](../ZilberPink/DirichletTruncation.lean) identifies the fixed-coordinate integral with the actual Dirichlet integral over the moved region. For a positive character, [sign_of_local_limits](../ZilberPink/DirichletLocalSign.lean) gives the required distributional sign if, on an open neighborhood of every chart point, the whole energy is a pointwise limit of positive energies locally represented at every parameter by such stationary compact families. No derivative convergence is required. Existence and smooth dependence of minimizing families realizing these approximations remain separate analytic problems.

The unscaled Dirichlet integral uses sixteen times the density used for the whole energy. [sign_of_raw_limits](../ZilberPink/DirichletNormalization.lean) accepts limits of unscaled compact integrals tending to sixteen times the character energy and gives the sign for the character energy itself.

```lean
#print axioms ZilberPink.Energy.Dirichlet.curvature
#print axioms ZilberPink.Energy.Dirichlet.density_comp
#print axioms ZilberPink.Energy.Dirichlet.LocalMinimum.harmonic
#print axioms ZilberPink.Energy.Dirichlet.Family.first_variation
#print axioms ZilberPink.Energy.Dirichlet.Family.second_variation
#print axioms ZilberPink.Energy.Dirichlet.Family.variation_inequality
#print axioms ZilberPink.Energy.Dirichlet.stationaryAt_of_minimizing_motion
#print axioms ZilberPink.Energy.PlaneAtlas.exists_flux_of_stationary_limit
#print axioms ZilberPink.Energy.Characters.Family.sign_of_local_limits
#print axioms ZilberPink.Energy.Characters.Family.sign_of_raw_limits
```

### Exhaustion with fixed Dirichlet values

Fix a flat cover over the complement of a finite subset of the complex plane, a matrix representation and any equivariant positive Hermitian reference metric $K$ of class $C^1$ and finite energy. [Compact trial approximation](../ZilberPink/DirichletExhaustCompetitor.lean) shows that one may require the global competitors to equal $K$ off a compact set without changing the whole energy. For a competitor $H$, [the clipping operation](../ZilberPink/DirichletExhaustClip.lean) is
$$
H_s=(H^{-1}+sK^{-1})^{-1}+sK,\qquad s>0.
$$
It lies between $sK$ and $(s^{-1}+s)K$. Its density is at most four times the density of $H$ plus six times that of $K$ and tends pointwise to the density of $H$ as $s$ tends to zero. For fixed $s$, [interpolation with the reference](../ZilberPink/DirichletExhaustLimits.lean) uses [smooth compactly supported cutoffs](../ZilberPink/DirichletCutoffPlane.lean) whose squared gradient integrals tend to zero. Both operations respect changes of flat frame.

On a compact region $D$ inside the base, [Trial](../ZilberPink/DirichletCollarTrial.lean) requires an equivariant positive Hermitian metric only over $D$, with local $C^1$ extensions across the frontier. The Dirichlet competitors agree with $K$ pointwise on the frontier. If that frontier has area zero, [shrinking the collar](../ZilberPink/DirichletCollarLimit.lean) gives global $C^1$ competitors with the same limiting energy on $D$. The cutoff gradient times distance to the frontier stays bounded, and the difference of the two metric representatives vanishes at least linearly there.

[boundaryEnergy_tendsto](../ZilberPink/DirichletBoundaryEnergy.lean) proves that the infima of the unscaled integrals with these Dirichlet values converge to sixteen times the whole energy. It applies to any sequence of compact subsets with frontiers of area zero whose interiors eventually contain each compact subset of the base. The theorem includes the plane without punctures. It proves pointwise convergence of infima and does not assert their attainment or smoothness of minimizers in a parameter.

```lean
#print axioms ZilberPink.Energy.Dirichlet.exists_cutoffSequence
#print axioms ZilberPink.Energy.Dirichlet.total_clipped
#print axioms ZilberPink.Energy.Dirichlet.total_joined
#print axioms ZilberPink.Energy.Dirichlet.exists_compact_trial
#print axioms ZilberPink.Energy.Dirichlet.Trial.patched_tendsto
#print axioms ZilberPink.Energy.Dirichlet.boundaryEnergy_eq
#print axioms ZilberPink.Energy.Dirichlet.boundaryEnergy_tendsto
```

### The reciprocal sign for minimizing families

[Trial.localMinimum](../ZilberPink/DirichletCriterionMinimum.lean) proves local minimality of a smooth representative in any open sheet of a compact Dirichlet minimizer on a free right deck cover. A replacement on a closed disk that agrees near its frontier extends equivariantly to every translate of the sheet. This supplies the local variation tests and thus the harmonic equation without taking the latter as a hypothesis.

[MinimizingMotion](../ZilberPink/DirichletCriterionMotion.lean) describes a family of compact Dirichlet problems near a parameter. The spatial motion is a homeomorphism of the plane, smooth near the compact region and holomorphic in the parameter, and centered at the identity. The local matrix representatives are jointly smooth in these coordinates with constant invertible changes of frame as germs. Their values on the frontier are fixed in the parameter. For each nearby parameter, an admissible trial must attain the boundary infimum, and the smooth representatives on the interior must give this metric in local sheets.

[MinimizingExhaustion](../ZilberPink/DirichletCriterionLimit.lean) requires such families on a common parameter neighborhood for a sequence of compact subsets exhausting the base at each parameter. Each frontier must have area zero and the reference must have finite energy. [Positive regularization](../ZilberPink/DirichletCriterionShift.lean) permits individual truncations to have zero energy. [sign_of_minimizing_exhaustions](../ZilberPink/DirichletCriterionCharacter.lean) proves the distributional reciprocal sign for a positive character given these families locally in its reference markings. This result derives the differential inequalities and the convergence to the whole energy. It leaves existence and smooth parameter dependence of the minimizing metrics open.

```lean
#print axioms ZilberPink.Energy.Dirichlet.Trial.localMinimum
#print axioms ZilberPink.Energy.Dirichlet.MinimizingMotion.stationaryAt
#print axioms ZilberPink.Energy.Dirichlet.StationaryAt.variation_shift
#print axioms ZilberPink.Energy.Dirichlet.MinimizingExhaustion.stationaryApprox
#print axioms ZilberPink.Energy.Characters.Family.sign_of_minimizing_exhaustions
```

The criterion also has a formulation on a single fixed path cover. [A small deformation](../ZilberPink/DirichletCriterionBumps.lean) moves the labeled punctures, is smooth in the plane and holomorphic in the parameter near the central parameter. [Comparison of markings](../ZilberPink/DirichletCriterionBranches.lean) identifies the whole energy in any such deformation with the germ of the character energy. Starting with radii $R,\epsilon$, the [round truncations](../ZilberPink/DirichletCriterionRound.lean) at index $n$ impose $|z|\le 4(n+R)$ and $|z-p|\ge\epsilon/(2(n+1))$ at every puncture. For $\epsilon>0$ they exhaust the plane minus its punctures and so do their images in the moved plane. Their frontiers have area zero.

[exists_round_data](../ZilberPink/DirichletCriterionFamily.lean) produces a local deformation, a representation of the chosen positive character and an equivariant reference metric of finite energy. For [sign_of_round_solutions](../ZilberPink/DirichletCriterionFamily.lean) one must be able to make these choices and choose radii so that, at every nearby parameter and each index, there are [smooth solutions](../ZilberPink/DirichletCriterionSolutions.lean). The solutions must attain the boundary infimum. In the original flat sheets their values must depend smoothly on the parameter and spatial point with a positive equivariant extension through the frontier. [The proof](../ZilberPink/DirichletCriterionExhaustion.lean) derives the centered moving coordinates, transitions, fixed boundary values, stationary inequalities and pointwise convergence used in the preceding criterion.

```lean
#print axioms ZilberPink.Energy.Dirichlet.round_exhausts
#print axioms ZilberPink.Energy.Dirichlet.exists_deformation
#print axioms ZilberPink.Energy.Dirichlet.SmoothSolutions.motion
#print axioms ZilberPink.Energy.Characters.Family.wholeEnergy_deformation
#print axioms ZilberPink.Energy.Characters.Family.exists_round_data
#print axioms ZilberPink.Energy.Characters.Family.sign_of_round_solutions
```

## Harmonic metrics and minimality

[HarmonicMetric](../ZilberPink/DirichletHarmonicMetric.lean) describes an equivariant matrix field on the cover. In each flat sheet it is smooth and positive definite near the compact region. Its [tension](../ZilberPink/DirichletHarmonicDivergence.lean) is the divergence of $H^{-1}dH$ and vanishes on the interior. For a region with frontier of area zero, [HarmonicMetric.minimum](../ZilberPink/DirichletHarmonicMinimum.lean) proves that a solution matching the reference on the frontier realizes the Dirichlet infimum. On a plane with finitely many punctures, [wholeEnergy_eq_of_harmonic](../ZilberPink/DirichletHarmonicWhole.lean) proves that a smooth harmonic flat metric with integrable density realizes the whole infimum, with the factor $1/16$.

The comparison uses a [matrix pencil](../ZilberPink/DirichletHarmonicPencil.lean) joining the harmonic metric $H$ to a global $C^1$ competitor $K$. For $0<s\le 1$, let $J=(1-s)H+sK$, $a=J^{-1}H$ and $b=J^{-1}K$. For each real coordinate derivative, let $A=H^{-1}\partial H$ and $B=K^{-1}\partial K$. [Two trace squares](../ZilberPink/DirichletHarmonicSquare.lean) bound $2\operatorname{Re}\operatorname{tr}(A\,\partial(b-a))$ by $\operatorname{Re}\operatorname{tr}((B^2-A^2)ab)$. Summing over the two coordinates gives a [divergence](../ZilberPink/DirichletHarmonicField.lean) on the left. The flux [agrees in overlapping frames](../ZilberPink/DirichletHarmonicChange.lean) and vanishes on the frontier. The identity $\partial_s(sb)=ab$ [integrates the right side](../ZilberPink/DirichletHarmonicTime.lean) to the density difference. [Integration on the compact region](../ZilberPink/DirichletHarmonicPair.lean) and [collar approximation](../ZilberPink/DirichletBoundaryEnergy.lean) then give the bound for all trials.

For the moving problem of [§3.1](../../main.tex), [HarmonicSolutions](../ZilberPink/DirichletHarmonicFamily.lean) requires a locally parameterized solution on a fixed cover. The boundary values are prescribed in the original coordinates, the equation is imposed in the moved coordinates, and joint smoothness is tested in flat sheets up to the frontier. [sign_of_round_harmonic](../ZilberPink/DirichletHarmonicSign.lean) deduces the reciprocal sign if each character sheet admits such solutions on all round truncations, locally at each parameter of a common open neighborhood, with one integrable reference. The criterion does not assume minimality. Existence and smooth parameter dependence of these solutions remain open. The integrable reference supplied by positivity of the character is initially only $C^1$. The comparison proves minimality in the library’s $C^1$ trial class and does not identify its infimum with the manuscript’s Sobolev infimum.

```lean
#print axioms ZilberPink.Energy.Dirichlet.Comparison.tension_eq
#print axioms ZilberPink.Energy.Dirichlet.Comparison.lower
#print axioms ZilberPink.Energy.Dirichlet.Comparison.differential_bound
#print axioms ZilberPink.Energy.Dirichlet.Comparison.Pair.energy_nonneg
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.minimum
#print axioms ZilberPink.Energy.Dirichlet.wholeEnergy_eq_of_harmonic
#print axioms ZilberPink.Energy.Dirichlet.Deformation.RoundHarmonic.roundSolutions
#print axioms ZilberPink.Energy.Characters.Family.sign_of_round_harmonic
```

## Conditional lifting

An earlier, abstract formulation uses independent family assumptions. [`fiber_estimates`](../ZilberPink/YWFamily.lean) supplies the fiber alphabet, generation and size estimates in [`FamilyData`](../ZilberPink/Energy/Family.lean) once the marked configuration and scalar energies have the indicated bounds. The base data, degree estimate, actual transported energy paths and their measured chains remain separate premises. [`eventual_variable_lifting`](../ZilberPink/YWPrecision.lean) allows the initial energy and its reciprocal to grow polynomially in the subpower scale. Under these bounds and the family hypotheses the integral and reduced stabilizers coincide eventually, and the orbits are finite with the same cardinality.

The manuscript compares its analytic argument with the work of Kim, Wan and Zhang on closed surfaces. It uses Słodkowski’s extension theorem for holomorphic motions for the disk Lipschitz estimate. See the [references and review](../../REVIEW.md). Neither analytic theorem is assumed as a Lean axiom. The disk argument for short traces above is independent of the variation formula.

## Conjugation and the degree of the cover

The [total space](../ZilberPink/CharacterTube.lean) consists of pairs of a parameter and a point of its punctured plane. The mark gives a section. The [classical loop sequence](../ZilberPink/CharacterLoopFamily.lean) is split exact, with injective fiber map. [Transport along the section](../ZilberPink/CharacterAction.lean) acts on a label by substitution of the inverse conjugation automorphism. In particular the subgroup fixing the label in the cover is the one fixing that function on all fiber loops. For a matrix trace the inner action of the fiber is trivial. Its [orbit under the whole total group](../ZilberPink/CharacterTotalOrbit.lean) is exactly the set of reachable labels above the initial parameter.

For a nonempty puncture set and an integral trace, finiteness is equivalent to finiteness of the orbit of its continuous dyadic extension under the completed total group. At precision $m$, [reduced_index](../ZilberPink/CharacterProfiniteDegree.lean) identifies the classical stabilizer index with the size of the orbit of the completed trace modulo $2^m$. Restriction to a dense group distinguishes the orbit elements, and the finite image of the ordinary group is closed. For a connected parameter cover of finite degree, [degree_index](../ZilberPink/CharacterIndex.lean) multiplies this index by the original degree. These identifications use classical groups and their profinite completions. They give no action of field automorphisms by themselves.

Under [pullback of the family](../ZilberPink/CharacterIndexPull.lean), finite orbit on the new base implies finite orbit on the old one if the image of the induced map on fundamental groups has finite index. This applies, for example, to testing the stabilizer on a suitable curve. Constructing such curves with the required bounds is a separate issue.

## Bounds from equations on a parameter curve

A [configuration](../ZilberPink/CharacterUnmarkedHeight.lean) has locally holomorphic punctures. Lean supplies the continuous mark $1+\sum_i|z_i|$, so the [equation tests](../ZilberPink/ParameterProjective.lean) only concern the punctures and inverse differences between distinct punctures. Each equation has bounded degree in each variable and bounded projective field height. The deleted parameter values must include all roots of its leading coefficient in the fiber variable.

For the marked parameter and the deleted values, [pairwise separation](../ZilberPink/ParameterPair.lean) works with individual fields of bounded degree and individual bounds on conjugates and denominators. In particular, let a nonzero polynomial of degree at most $d$ over a field of degree $r$ have multiplicative projective field height at most $2^h$. [Each root](../ZilberPink/ParameterRootHeight.lean) satisfies the clearing test in degree $rd$ with exponent $2d+h(d+1)$. Here the field height is taken before the root of order $r$ used to normalize the absolute height. The pairwise estimates need no field containing all the punctures simultaneously.

[The resulting test on a curve](../ZilberPink/CharacterArithmeticCurve.lean) gives integral invariance when the reduced trace is fixed. It requires a positive integral character, the energy limit test, the equation and parameter bounds, and sufficient precision relative to the degree and the initial energy. The arithmetic construction of curves and equations satisfying all these bounds simultaneously remains open.

See the [auxiliary-curve argument](PARAMETERS.md#the-auxiliary-curves-in-71) for the specialization and discriminant estimates, construction of the algebraic curve and transfer to an open of its image under these bounds.

## Uniform estimates and uniqueness

The [Bochner identity](../ZilberPink/DirichletBochner.lean) writes the Laplacian of the energy density of a harmonic metric as two nonnegative trace squares. By the [planar maximum principle](../ZilberPink/DirichletBochnerMaximum.lean), [the density on the entire region](../ZilberPink/DirichletBochnerBound.lean) is bounded by any bound on the frontier. This holds on compact regions and does not require a smooth frontier.

For rank $r>0$ the [comparison scalar](../ZilberPink/DirichletDistanceEstimate.lean) is
$$
\delta(H,K) = \operatorname{arcosh}
  \left(\frac{\operatorname{Re}\operatorname{tr}(H^{-1}K+K^{-1}H)}{2r}\right).
$$
It vanishes exactly when $H=K$. No identification with a geodesic distance is required. For smooth metrics, with $H$ harmonic, its Laplacian away from coincidence is bounded below by minus the norm of the tension of $K$. The proof uses a [weighted Frobenius product](../ZilberPink/DirichletDistancePair.lean), a [Cauchy–Schwarz estimate](../ZilberPink/DirichletDistanceSquare.lean) and [derivatives of the relative trace](../ZilberPink/DirichletDistanceRate.lean). The [comparison principle](../ZilberPink/DirichletDistanceBound.lean) tests the upper bound only where the comparison scalar is positive. In particular [harmonic extensions with the same boundary values agree on the truncation](../ZilberPink/DirichletDistanceUnique.lean), including in rank zero.

On a compact region with [regular boundary](../ZilberPink/DirichletDistanceRegular.lean), an [exterior tangent disk](../ZilberPink/DirichletDistanceSupport.lean) gives an [explicit scalar barrier](../ZilberPink/DirichletDistanceDisk.lean). [Second derivatives at boundary contact](../ZilberPink/DirichletDistanceBoundary.lean) control the boundary gradient. If $H$ and $K$ have the same boundary values, $b$ bounds the norm of the tension of $K$ and $d$ bounds its boundary energy density, [uniform_bounds](../ZilberPink/DirichletDistanceUniform.lean) gives $\delta(H,K)\le C b$ and energy density at most $2d+Crb^2$ for $H$ with a single constant $C$ depending only on the region. [family_bounds](../ZilberPink/DirichletDistanceCompact.lean) obtains common bounds for the density of every solution and the Frobenius norms of its matrix and inverse relative to the traces of the reference and its inverse. The reference varies smoothly in sheets over a compact parameter set. The representation may vary, and the solutions themselves need not depend continuously on the parameter. [Round exhaustions with regular boundary](../ZilberPink/DirichletDistanceRound.lean) always exist, also after the smooth deformations used here. The estimates have no asserted uniformity as the truncation grows.

These results prove a priori estimates used in the continuity argument of [§3.1](../../main.tex). Existence, parameter dependence, elliptic regularity up to the boundary and compactness in a smooth function space still require further arguments.

```lean
#print axioms ZilberPink.Energy.Dirichlet.bochner
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.gradient_bound
#print axioms ZilberPink.Energy.Dirichlet.TraceDistance.lap_delta
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.distance_bound
#print axioms ZilberPink.Energy.Dirichlet.HarmonicMetric.unique
#print axioms ZilberPink.Energy.Dirichlet.RegularBoundary.uniform_bounds
#print axioms ZilberPink.Energy.Dirichlet.RegularBoundary.family_bounds
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_regular_round
```

## Parameter variation without a stationary solution

The following argument develops an alternative to the smooth minimizing family in [§3.1](../../main.tex). [Trials](../ZilberPink/DirichletWeightedData.lean) specifies a marked, smooth, positive Hermitian family on a compact planar truncation with a null frontier. It requires fixed Dirichlet boundary values, a holomorphic Beltrami germ centered at the parameter, and locally constant transitions. Both the spatial and parameter tensions are unrestricted. For $c\in\mathbb C$, put $a=(\Re c,-\Im c)$ and $L_c=\Delta+4a\cdot\nabla+2|c|^2$. The [integrated estimate](../ZilberPink/DirichletWeightedLaplacian.lean) bounds $L_c$ of the trial energy below by $-2$ times the integrated real trace pairing of the spatial tension with the sum of the parameter tension and $2H^{-1}\partial_a H$. The first-order term matters even when the ordinary parameter tension vanishes.

For a step $s$ and displacements $d\in\{1,-1,i,-i\}$, use the metric weights $(1+s\,a\cdot d)/4$. The [matrix average](../ZilberPink/DirichletWeightedMean.lean) is the midpoint of the weighted arithmetic and harmonic means of the four neighboring metrics. Its derivative at $s=0$ vanishes. Its second derivative, after left multiplication by the inverse metric, is half the weighted parameter tension. For [transitions independent of the parameter](../ZilberPink/DirichletWeightedTransition.lean), the averaged field is itself a trial in a fixed planar chart. [The comparison](../ZilberPink/DirichletWeightedComparison.lean) shows that the average of the four neighboring energies with weights $(1+s\,a\cdot d)^2/4$, minus the energy of this metric, has zero value, zero first derivative and nonnegative second derivative at zero. Any real extension of this difference with third derivative bounded by $C$ on $[0,s]$ is bounded below there at $s$ by $-Cs^3$.

[The comparison criterion](../ZilberPink/DirichletWeightedCriterion.lean) applies to any positive, locally Lipschitz energy on a plane atlas. For every compact parameter set $K$ in a local chart and every $c$, [the input](../ZilberPink/DirichletWeightedApprox.lean) requires a common mass bound $M$. For every $\epsilon>0$ it requires one mesh $0<s\le\epsilon$ and continuous majorants $G_j$ of the energy $E$ on $K$, with $\int_K(G_0-E)\le\epsilon$. For $0\le j s^2/4\le1$, require $\int_K G_j\le M$ and $G_{j+1}$ bounded above on $K$ by the four neighboring values of $G_j$ with the squared weights, plus $s^2\epsilon/4$. A second smooth test controls the error above $E$. [Iteration](../ZilberPink/DirichletWeightedControl.lean) gives $L_c E\ge0$ in distributions. [Smoothing and optimization over $c$](../ZilberPink/DirichletWeightedSign.lean) then give the weak sign for $-1/E$.

[The derivative bound](../ZilberPink/DirichletWeightedJet.lean) controls an arbitrary finite iteration of constant convex mixing and pointwise inversion at a germ. It assumes a common [accretivity bound](../ZilberPink/DirichletWeightedAccretive.lean) and compact bounds for the initial germs at each fixed list of real directional derivatives. The proof encodes one derivative at a time in an upper triangular matrix. Its diagonal contains the original matrix twice and its upper block contains a small multiple of the derivative. Inversion and convex combinations commute with this construction. The resulting bounds are independent of the depth of the iteration.

The [construction below](#the-reciprocal-sign-for-the-whole-energy-infimum) supplies the comparison sequences, the uniform integrated mass bound and the error bound on a common mesh.

### Weighted comparison audit

```lean
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.drift_bound
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.lap_bound
#print axioms ZilberPink.Energy.Dirichlet.Weighted.DD_average
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.margin_jet
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Trials.comparison
#print axioms ZilberPink.Energy.Dirichlet.Weighted.JetBound.mixtures
#print axioms ZilberPink.Energy.Dirichlet.Weighted.distribution_of_steps
#print axioms ZilberPink.Energy.Characters.sign_of_mesh_comparisons
```

## The reciprocal sign for the whole-energy infimum

Let $E(t)$ be the infimum of the [integrated Hermitian densities divided by 16](../ZilberPink/YFWhole.lean) over the $C^1$ equivariant metrics of finite energy on the covering moved by $t$. The [whole-energy theorem](../ZilberPink/DirichletIterationWhole.lean) takes a fixed complex matrix representation on a [flat cover](../ZilberPink/YHCover.lean) of a plane with finitely many punctures and at least one finite-energy competitor. The [motion](../ZilberPink/DirichletCriterionPlane.lean) is by smooth planar diffeomorphisms with spatial derivatives within $1/16$ of the identity everywhere. It is jointly smooth and holomorphic in the parameter on the open parameter set. These hypotheses give [local Lipschitz continuity of $E$](../ZilberPink/DirichletIterationMotion.lean). For positive reference infimum the theorem proves

$$
\int \nabla f\cdot\nabla(-1/E)\le 0
$$

for every nonnegative smooth test $f$ with compact support in the parameter set. Thus $-1/E$ is weakly subharmonic. For [holomorphic branches of punctures](../ZilberPink/CharacterBranches.lean) over a covering of a punctured parameter plane, [Family.reciprocalSign](../ZilberPink/DirichletIterationSign.lean) constructs the [local motions](../ZilberPink/DirichletCriterionBranches.lean) and proves this sign on the covering of any [positive character](../ZilberPink/CharacterRealization.lean). Positivity means the integral traces have a semisimple realization of the specified rank with finite-energy competitors and strictly positive infimum.

[§3.1 of the manuscript](../../main.tex) derives a reciprocal inequality using smooth Dirichlet minimizers, and cites Kim, Wan and Zhang for a related result on closed surfaces. The following discrete argument bypasses existence and parameter dependence of those minimizers. It does not establish the sharp hyperbolic Lipschitz constant stated in the manuscript.

Fix $c\in\mathbb C$, $a=(\Re c,-\Im c)$ and $L_c=\Delta+4a\cdot\nabla+2|c|^2$. On a compact parameter set $W$, [finitely many competitors](../ZilberPink/DirichletIterationTrial.lean) approximate $16E$ and agree off a common compact spatial region. [Simultaneous smoothing](../ZilberPink/TrialSmoothFamily.lean) controls the total and discarded energy. [Smooth switches](../ZilberPink/DirichletIterationSelect.lean) select competitors with arbitrarily small integrated excess. The resulting [initial metric family](../ZilberPink/DirichletIterationStart.lean) is fixed at the ends.

For $d\in\{1,-1,i,-i\}$, take weights $(1+s\,a\cdot d)/4$ and replace the metric at $t$ by the [midpoint of the weighted arithmetic and harmonic means](../ZilberPink/DirichletIterationMean.lean) at $t+sd$. The second derivative in $s$ at zero cancels the term containing the spatial tension in the [energy inequality](../ZilberPink/DirichletWeightedLaplacian.lean). [Derivative bounds independent of the iteration count](../ZilberPink/DirichletWeightedJet.lean) give a [single cubic error bound](../ZilberPink/DirichletIterationUniform.lean) $Cs^3$ for all steps of this family. Given $\epsilon>0$, choose the family first and then choose $0<s\le\epsilon$ with $Cs^3\le\epsilon s^2/4$. With $h=s^2/4$, the [continuous majorants](../ZilberPink/DirichletIterationApprox.lean) satisfy, on $W$,

$$
G_j\ge16E,\qquad \int_W (G_0-16E)\le\epsilon,\qquad
G_{j+1}(t)\le\tfrac14\sum_d (1+s\,a\cdot d)^2 G_j(t+sd)+h\epsilon.
$$

For $jh\le1$, the [mass bound](../ZilberPink/DirichletIterationMass.lean) on $\int_W G_j$ is independent of $\epsilon,s,j$. Testing the recurrence against a nonnegative smooth function and [a second test controlling excess](../ZilberPink/DirichletWeightedControl.lean) gives $L_c E\ge0$ in distributions. [Mollification and optimization over $c$](../ZilberPink/DirichletWeightedSign.lean) yield the sign above.

### Smoothing on a common region

On each sheet, [convolution with normalized nonnegative kernels](../ZilberPink/TrialSmoothKernels.lean) preserves positive definiteness. Flat changes of marking act linearly on matrices and commute with [the local means](../ZilberPink/TrialSmoothEquivariance.lean). A cutoff blends the means with the original metrics. The [first derivatives converge](../ZilberPink/TrialSmoothLimit.lean) even as the evaluation point and direction vary. Compactness gives convergence uniform on the support of the cutoff and for all directions in a fixed ball.

The derivatives of all inverse motions send the two unit directions into that ball. This gives [one integral upper bound](../ZilberPink/TrialSmoothTotal.lean) at every parameter and on every measurable subset, including the ends. Approximating a finite collection with the same kernel and cutoff [preserves agreement](../ZilberPink/TrialSmoothCommon.lean) outside the enlarged region.

### Whole-energy audit

```lean
#print axioms ZilberPink.Energy.Dirichlet.Weighted.Packet.uniform_error
#print axioms ZilberPink.Energy.Dirichlet.Weighted.iterate_mass
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_smooth_competitors
#print axioms ZilberPink.Energy.Dirichlet.Deformation.exists_seed
#print axioms ZilberPink.Energy.Dirichlet.Weighted.approxSteps_of_seeds
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_locallyLipschitz
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_distribution
#print axioms ZilberPink.Energy.Dirichlet.Deformation.wholeEnergy_reciprocal_sign
#print axioms ZilberPink.Energy.Characters.Family.reciprocalSign
```

## Weil energy on marked punctured planes

[§3.1 of the manuscript](../../main.tex#L1187) allows locally $W^{1,2}$ maps to $\mathrm{GL}_r(\mathbb C)/\mathrm U(r)$. In Lean, [the competitors](../ZilberPink/YFWhole.lean) are equivariant, positive definite Hermitian matrix fields $H$ of class $C^1$ in flat coordinates, with integrable density. The energy is the integral on the base of
$$
\tfrac1{16}\Re\operatorname{tr}\big[(H^{-1}H_x)^2+(H^{-1}H_y)^2\big].
$$
The normalization uses the metric matrix in place of a frame. Equality of the two infima for the two classes of competitors has not been formalized.

For any pure polarized integral variation of rank $r$ on $\mathbb C\setminus P$, and any mark there, [the Weil metric attains the Lean infimum](../ZilberPink/WeilEnergyMinimum.lean). [Its energy is at most](../ZilberPink/WeilEnergyBound.lean) $C(r)|P|^2$. The finite punctures can be arbitrarily close. Infinity is already omitted. For $P=\varnothing$ the energy is zero. The more general planar result uses an [equivariant map to based path classes](../ZilberPink/WeilEnergyMetric.lean) whose projection preserves holomorphic disks.

In the [reference marking](../ZilberPink/WeilEnergyFrame.lean), $H=Q^t h(i)$ for the Weil operator $h(i)$. For an operator acting by fixed scalars on these components, [its holomorphic derivative](../ZilberPink/WeilHarmonicLower.lean) maps each component into the one a step lower. If $A$ acts by $2p-w$ on the component of index $p$, the [two logarithmic derivatives](../ZilberPink/WeilHarmonicConjugation.lean) are $H^{-1}\partial H=-\partial A$ and $H^{-1}\bar\partial H=\bar\partial A$. Commuting mixed derivatives gives [zero tension](../ZilberPink/WeilHarmonicTension.lean). For integrability, [paired norm estimates](../ZilberPink/WeilDiskPair.lean) and [successive harmonic approximations](../ZilberPink/WeilDiskDyadic.lean) give a [derivative bound on disks](../ZilberPink/WeilDiskSpeed.lean) uniform in the weight, Hodge indices and polarization. [Integration using annuli](../ZilberPink/WeilEnergyArea.lean) gives the bound independent of separation.

### Which hypotheses have been removed

For geometric systems the [energy guide's conditional lifting statements](ENERGY.md#bounds-from-equations-on-a-parameter-curve) can be strengthened. The [reciprocal sign](../ZilberPink/DirichletIterationSign.lean) is already proved. A [nearby Hodge character](../ZilberPink/WeilTraceNearby.lean) is an integral trace function pulled back from a rank-$r$ variation by a plane diffeomorphism taking punctures and mark to punctures and mark. Both maps are $C^1$ and the forward derivative differs from the identity in operator norm by at most $1/16$ everywhere. There are only finitely many such characters on each fixed marked plane.

For [§§3.2–3.3](../../main.tex#L1479), [the reduced and integral character covers agree](../ZilberPink/WeilTracePrecision.lean) if $m>C(r)K^{232}$ and the initial trace admits a nearby Hodge realization. The parameter cover has finite fiber and holomorphic puncture branches. The budget $K$ bounds the rank, puncture counts, marked parameter scale, reduced degree and the [configuration bounds along the truncations](../ZilberPink/CharacterPrecision.lean). It includes the additive units in the theorem. A separate energy budget or positive period assumption is unnecessary. For the root systems of [§7.1](../../main.tex), [automatic-mark](../ZilberPink/WeilEnergyEquations.lean) and [prescribed-mark](../ZilberPink/WeilTraceMarked.lean) tests allow varying realizations. Equation and clearing sizes must be subpower in the precision, and invariance of the reduced label remains a hypothesis. Whole-plane attainment at a Hodge parameter gives no smooth family of minimizing metrics at other parameters.

See the [criterion for trace residues on a fixed curve](TRACE.md#a-finite-arithmetic-test-on-a-fixed-curve).
