# Dyadic traces and the two embedding packets

[Proofs by topic](README.md) · [Exact statement and open problems](../THEOREM.md)

For a fixed arithmetic punctured line and a pointed covering curve, see the [construction of the Galois action](COVERS.md#the-pointed-galois-action) and [the resulting trace, direct image and adjoint criteria](COVERS.md#which-arithmetic-traces-are-controlled). The conditions concerning more general bases and families are described below. The [arithmetic transport guide](ARITHMETIC-JETS.md) gives the height slope and explains which residue each operator reads.

[Section 2 of the manuscript](../../main.tex) seeks congruence of a pointed system under arithmetic transport at precisions growing as a power of the approximation scale. [`Markings.eventual_congruence_of_rectangles`](../ZilberPink/YARectangle.lean) proves a conditional form of this assertion. The [arithmetic curve construction](#arithmetic-packets-at-a-fixed-algebraic-parameter) supplies actual packets from a putative infinite orbit. **The arithmetic and Hodge inputs needed to realize the geometric experiment remain open.** The normalized group action, finite digit experiment, probability selection and recovery of second moments have independent proofs.

[Spectral comparison over a number field](ADELIC-SPECTRUM.md) establishes the blocked order and its spectral characterization in the cited adelic preprint. The remaining height and price estimates are required for comparison of the two packets.

## Normalization and the fixed base change

The data in [`Trace.Markings`](../ZilberPink/YASetup.lean) include a finitely generated group of ordinary words $W$, a dense homomorphism to a topological group $F$, and an action of $\Gamma$ on $F$ by continuous group automorphisms. A state consists of a continuous matrix representation $P$ of $F$ over $\mathbb Z_2$ and a row $\tau$. Its marked coefficient at $a$ is $\tau P(a)e$ for a distinguished basis column $e$. The prescribed linear combinations of the ordinary words applied to $e$ give all basis columns. The distinguished combination is supported on the identity word. [`Markings.exists_state`](../ZilberPink/YAProfinite.lean) gives a continuous extension of every such ordinary system to Mathlib’s profinite completion.

For the regular representation of a span algebra, [`regular_coefficient`](../ZilberPink/Trace.lean) identifies this coefficient with the given trace functional on the original word. The trace of the left multiplication operator could have different multiplicities. `regular_det_ne_zero` gives a nonzero Gram determinant from nondegeneracy of the specified pairing. [`integral_regular`](../ZilberPink/YAIntegral.lean) verifies the dyadic hypotheses from an integral word basis and pairing.

[`Trace.exists_trace_markings`](../ZilberPink/YARealization.lean) constructs these data from **any positive-rank integral matrix representation** semisimple over a characteristic-zero field. The [integral span algebra](../ZilberPink/YASpan.lean) is free of finite rank. A diagonal entry sends the identity to $1$, giving a [basis with the identity as its first member](../ZilberPink/YAWordBasis.lean). All its members are integral linear combinations of one finite list of words. [Semisimple trace separation](../ZilberPink/RepresentationTrace.lean) gives nondegeneracy on this integral algebra. On the profinite completion the resulting continuous state has nonzero Gram determinant and its marked coefficients at all ordinary words are exactly the original matrix traces. The action of $\Gamma$ by substitutions is supplied as data.

The formal proof of Lemma 2.1 uses a [finite permutation action](../ZilberPink/YASubstitution.lean) on all continuous matrix representations of $F$ of dimension $2d$ modulo four, where $d$ is the dimension of $P$. Its kernel has finite index by finite generation and density. It is open if inverse substitution on the generators is continuous in $\Gamma$. This subgroup is fixed once and for all. It may be smaller than the kernel chosen in the manuscript using dual numbers.

On this kernel, [`Markings.act`](../ZilberPink/YAAction.lean) substitutes $\alpha_g^{-1}$, changes basis by the substituted columns $C_g$ and changes the row to $\tau C_g$. Lean proves $C_g\equiv1\bmod4$, invertibility, preservation of the distinguished column, the group law, and inverse substitution on the marked coefficient.

The [divided difference proof](../ZilberPink/YABlock.lean) uses the following genuine continuous integral representation when $P,Q$ agree modulo $2^n$.
$$
a\longmapsto
\begin{pmatrix}
P(a)&(Q(a)-P(a))/2^n\\
0&Q(a)
\end{pmatrix}.
$$
Its reduction modulo four is fixed by substitution. Consequently the difference of the two substituted word matrices agrees with the original difference modulo $2^{n+2}$. Normalization and conjugation preserve the extra two digits. [`Markings.displacement` and `Markings.depth_powers`](../ZilberPink/YADisplacement.lean) prove exact growth $n\mapsto n+j$ under the $2^j$th power for every finite initial depth. This construction removes the earlier Taylor certificate hypothesis for substitutions.

[`Trace.first_discrepancy`](../ZilberPink/Trace.lean) detects a finite depth $n$ at an ordinary word in a fixed finite list. The loss $c$ is the valuation of the original Gram determinant. The [tuple stabilizer](../ZilberPink/YAStabilizer.lean) has index exactly the number of reduced markings in the orbit. If the first $n$ digits are fixed, the index at precision $m\ge n$ is at most $2^{L(m-n)}$, with $L=ld^2+d$ for $l$ generators. [`isOpen_stabilizer` and `continuous_extension`](../ZilberPink/YAExtension.lean) prove openness and extend the finite representation to the semidirect product, with its marked column and row on the stabilizer. Continuity is in product coordinates, under the stated continuity of substitution in the acting group. [`extension_low`](../ZilberPink/YACompatible.lean) identifies the reductions modulo two and four of any such extension with the fixed system on the same low digits. Identifying this construction with an étale local system on a marking cover requires geometric comparison.

### Integral Hodge realization of the pointed trace

[The integral pointed system](../ZilberPink/AAHIntegral.lean) is available for every positive-rank variation on a smooth irreducible model, at any reference point. Its fiber has a basis of the [integer span](../ZilberPink/AAHOrder.lean) of the original fundamental-group matrices. The first basis element is the identity. The representation in these coordinates is left multiplication, and its marked row is trace in the **original** representation. Both marks are fixed by the reference Hodge torus. The translates of the marked vector [span the integral lattice](../ZilberPink/AAHCyclic.lean). The translates of the row span the rational dual, with no claim that they span the integral dual.

[The square construction](../ZilberPink/AAFSquare.lean) works without a density or irreducibility assumption on the original representation. A loop-invariant subspace stable under the Hodge torus at one point remains stable at every point in transported coordinates. Indeed semisimplicity gives a loop-equivariant projection, and the [fixed part on endomorphisms](../ZilberPink/AAFProjection.lean) controls how the transported torus conjugates that projection. On the square the span is stable under the two loop actions and the diagonal reference torus. Pull back the resulting integral subsystem to the slice with first coordinate fixed.

An integral retraction initially places the order inside the lattice of the square subsystem. Its [rank](../ZilberPink/AAHBasis.lean) equals the pointed rank because its complex span is the whole pointed fiber. The [basis columns](../ZilberPink/AAHColumns.lean) give an invertible rational matrix. The [new lattice](../ZilberPink/AAHLattice.lean) is exactly the image of the order in the original pointed coordinates, even when it has nontrivial index. Re-marking preserves the [Hodge identities](../ZilberPink/AAHHodge.lean), and one [positive integer multiple](../ZilberPink/AAHPolarization.lean) of the rational polarization is integral in every chart.

Given generators and a continuous substitution action on the profinite completion, [`SquareSpan.exists_order_markings`](../ZilberPink/AAHDyadic.lean) realizes a normalized dyadic state. On the fundamental group it is precisely scalar extension of the integral left action and row in the chosen basis. Its Gram determinant is nonzero, and every marked coefficient is the corresponding original trace. [Continuity on the completion](../ZilberPink/AAHCharacter.lean) identifies the full marked coefficient with the trace of the extended original representation. Invariance of the marked state at unbounded precision on one fixed finite-index subgroup contained in the substitution kernel then suffices for a finite orbit of this dyadic character. This construction is on one base. The arithmetic action for a varying family and the return estimates are separate requirements.


## What the digit experiments measure

At precision $t+s$ the sample consists of independent uniform labels modulo $2^{t+s}$. [`labelsEquiv`](../ZilberPink/YYDigits.lean) separates one unread string of $t$ bits from the other data. [`uniformConditional_split`](../ZilberPink/YYUniform.lean) identifies conditional Shannon entropy calculated from the full sample with the mixture over these backgrounds.

* [`gateEntropy_lower`](../ZilberPink/YYGate.lean) uses one entry $c+2^t u$ of the gate, where $u$ is odd and $s\le t$. It gives $\operatorname{Ent}(gE\mid E)\ge s\log 2-\log(|c|+2)$ for the joint upper reading $E$. The label input to the transformed reading is multiplied by the transpose. The proof derives the scalar reading including the carry and bounds the conditional atoms.
* [`markedGate_lower`](../ZilberPink/YYMarkedGate.lean) obtains that entry from a genuine first discrepancy. The reference shear acts on both real copies of the pointed and scalar wires, in the basis translated by the test word. The general one-entry result allows other choices of the remaining basis columns.
* [`balance_gate`](../ZilberPink/YYBalance.lean) gives balance after any invertible gate. [`swap_entropy`](../ZilberPink/YYSwap.lean) computes exactly $d_0s\log 2$ even given the entire original external label. [`identity_shear_entropy`](../ZilberPink/YYCarry.lean) bounds the conditional entropy of the joint readings by $d_0\log 2$ in both directions using one carry per real wire. These calculations apply to the ideal label operations.

## Selection and distance recovery

[`Replica.SmallMeans.select`](../ZilberPink/YYVolumeSelection.lean) starts with integrable nonnegative errors. For each test and tolerance the mean must eventually be small in the cloud at each fixed replica, with the outer scale threshold uniform in the replica. Markov’s inequality gives simultaneous success of finite lists with probability at least $1/2$. The [finite intersection argument](../ZilberPink/YYReplica.lean) retains unboundedly many replicas with positive mass for every selected finite prefix. A [diagonal choice](../ZilberPink/YYSimultaneous.lean) uses one sample per cloud index for all replicas, stabilizes finite place data on the cloud ultrafilter, and imposes countably many template requirements having limiting probability one. The test prefix grows at the outer scale and its tolerance tends to zero. No independence across replicas is needed.

[`volumeAgreement_of_selection`](../ZilberPink/YYSelectedVolumes.lean) applies to **any** later choice among those successful replicas, given inner limits of the volume differences and their domination by the listed errors.

The analytic result in [`VolumeAgreement.squaredDistances`](../ZilberPink/YYVolumeDistance.lean) works with arbitrary probability measures on $\mathbb R$ of finite second moment. In signal units, the two oriented tests at threshold $z$ are expectations of $(\xi-z)_+$ and $(-\xi-z)_+$. [`Mesh.error_sq_le`](../ZilberPink/YYMesh.lean) bounds the midpoint error squared by the mesh spacing squared plus one quarter of the quadratic tail beyond twice the covered radius. A [finite quadrature](../ZilberPink/YYQuadrature.lean) telescopes the drop of $(|\xi|-z)_+^2$. Agreement of the tests at nonnegative rational thresholds and [uniformly small quadratic tails](../ZilberPink/YYSecondMoment.lean) suffice to recover agreement of the second moments. The common spectator correction cancels. The inputs include the displacement inequality for the geometric tests, the endpoint and midpoint tails, and the distance interpretation of the midpoint laws.

## Scope of the arithmetic conclusion

[`Trace.vanishing_ratio_of_volumeTests`](../ZilberPink/YYTraceVolumes.lean) combines the recovery theorem and the digit bound. The reference and comparison bounds are required separately, up to errors tending to zero. With the amplitudes in the manuscript, they imply $s/r\to0$ without a prior limit for the entropy or digit ratio.

For a failure at the target precision, the minimum depth and squaring produce a potential discrepancy with $s\le t$ and a stabilizer of index at most $2^{L(c+2s)}$. [`packet_small`](../ZilberPink/YAScale.lean) checks the height-to-mass calculation for $r=\log K$, $s=\lfloor\theta\log_2 K\rfloor$, target $\lfloor K^\beta\rfloor$, and $\alpha+\beta+2L\theta<1$, **given** the return cost bound.

[`Markings.eventual_congruence_of_rectangles`](../ZilberPink/YARectangle.lean) takes separate rectangle estimates, volume agreement and tail control along every ultrafilter carrying a sequence of potential discrepancies. It also requires a nonzero Gram determinant, integral marked coefficients on the test list, $r\to\infty$ and $s\ge\delta r$ eventually for some fixed $\delta>0$. Here $\delta$ is a lower bound on a ratio, independent of the packet mass. These are proof obligations under a hypothetical sequence of discrepancies. The resulting contradiction rules out every such sequence. The conclusion is equality of the whole reduced pointed system at the target precision. [`finite_orbit_of_precision`](../ZilberPink/YACongruence.lean) gives finite character orbit if **one fixed finite-index subgroup** fixes the system at unbounded precisions. Varying groups in the scale theorem do not by themselves give this hypothesis.

### What the rectangle premise says for a fixed group

[`Markings.RectangleHypothesis`](../ZilberPink/AAMBands.lean) is the comparison premise of `eventual_congruence_of_rectangles`. It asks for bounds only on an ultrafilter carrying candidates. If the orbit of the full marked coefficient under inverse substitution is finite, then each ordinary word takes finitely many values. The valuations of nonzero differences at that word are bounded. A growing band therefore excludes every candidate at that word, and the comparison premise holds without furnishing any rectangle.

With finitely many generators, nonzero Gram determinant and integer coefficients on the finite test list, [taking the full substitution kernel at every scale](../ZilberPink/AAMFixed.lean) gives an **equivalence**. The comparison premise at the single choice $s_i=q_i=r_i=i$ is equivalent to a finite coefficient orbit under the whole acting group. It is also equivalent to the entire kernel fixing the normalized state, or fixing it at every precision. [A separate algebraic proof](../ZilberPink/AAMDepth.lean) of the equivalence between finite orbit and invariance needs only the Gram determinant and finite generation. If the kernel moves the state, some candidate exists at every sufficiently high target precision and every positive band width. For a pointed trace system [the same criterion](../ZilberPink/AAMCharacter.lean) applies to the orbit of the matrix trace of the original dyadic representation. This equivalence supplies no independent arithmetic estimate. [For varying groups](../ZilberPink/AAMRecurring.lean), one sufficient extra condition is that every element of one fixed finite-index subgroup lying in the kernel occurs in the images frequently as the precision grows.

The [trace comparison in §2.2](../../main.tex#L450-L480) concerns two embedding packets of a **given** arithmetic finite local system, with conditions on their masses, heights and distance to the original parameter. The [two rectangle bounds](../../main.tex#L640-L652) use a geometric comparison at one fixed pair of amplitudes. In [§2.3](../../main.tex#L1041-L1105) the manuscript first obtains packets from covers of possibly smaller-dimensional parameter components. Their fundamental-group images can vary with the scale. At a [number field point](../../main.tex#L1106-L1115) it uses a fixed Galois group after finite extension and logarithmically many digits. For example, $s=\lfloor\theta\log_2 k\rfloor$ and $r=\log k$. The ratio bound in Lean is separate from the packet mass. The abstract equivalence concerns the candidate implication for a fixed group. This abstract argument does not identify varying images with a fixed subgroup. The next construction treats the fixed arithmetic curve case.


## Arithmetic packets at a fixed algebraic parameter

[Packets for a projected curve](../ZilberPink/GaloisPacketCurve.lean) address the [number-field case of §2.3](../../main.tex#L1106-L1115). Fix an arithmetic curve projection on an irreducible model, an algebraic marked point, and a variation of positive rank $r$. Suppose the dyadic trace of its monodromy has **infinite** orbit under the pointed arithmetic action. Then there is one generating list $U$, one normalized integral trace realization of dimension $d\le r^2$, and one initial number field $E$ for the argument at every scale. Any specified number field inside $\overline{\mathbb Q}$ can be included in $E$. In particular the model data, parameter and marked point can remain fixed.

For precision $m$, the stabilizer of the reduced pointed system in $\mathrm{Gal}(\overline{\mathbb Q}/E)$ is open. Its [fixed field $K_m$](../ZilberPink/GaloisPacketMarking.lean) has degree $[E:\mathbb Q]D'$ over $\mathbb Q$, where $D'$ is the stabilizer index. The [extension](../ZilberPink/GaloisPacketExtension.lean) to the semidirect product with $\mathrm{Gal}(\overline{\mathbb Q}/K_m)$ is continuous in product coordinates. The arithmetic subgroup fixes the distinguished column and row. The first two binary digits, when available, agree with the original system with trivial arithmetic action on its marked fiber.

For any further finite data field $L\supseteq K_m$ inside $\overline{\mathbb Q}$, take all complex embeddings of $L$ extending the identity embedding of $K_m$, and all those extending the restriction of a selected $g\in\mathrm{Gal}(\overline{\mathbb Q}/E)$. The [two packets](../ZilberPink/GaloisPacketPair.lean) are disjoint whenever their reduced systems differ. They both lie over the original embedding of $E$ and have the same [exact mass](../ZilberPink/GaloisPacketMass.lean)

$$
\delta=\frac{1}{[E:\mathbb Q]D'}.
$$

This is a fraction of **all** complex embeddings of $L$. For any lift fixing $E$, membership of its restriction in a given packet is equivalent to equality of its translated reduced system with the prescribed one.

Put $b=|U|d^2+d$, let $c$ be the valuation of the nonzero trace Gram determinant, and fix $0<\theta$ with $2b\theta<1$. For $s=\lfloor\theta\log_2 k\rfloor$, [failure of finiteness](../ZilberPink/GaloisPacketLogarithm.lean) gives, for all sufficiently large $k$, a word from a single finite list, a translate, and a first differing digit $t$ with $s\le t\le s+c$. At $m=t+s$ the packets above exist, $D'\le2^{b(c+2s)}$, and the [cost estimate](../ZilberPink/GaloisPacketCost.lean) makes

$$
\frac{1+h+\log k+m}{\delta k}
$$

arbitrarily small for any fixed nonnegative height bound $h$. The translate and data field may vary with $k$. On any ultrafilter along which $k\to\infty$, the [same word](../ZilberPink/GaloisPacketWord.lean) can be used throughout. The choices of word, translates and fields then precede the choice of error tolerance.

This supplies actual embedding packets and profinite representations for a fixed algebraic base. The [comparison of traces in §2.2](../../main.tex#L450-L480) still needs the arithmetic and geometric estimates controlling the two rectangle experiments. The results here neither assume nor prove those estimates. There is no approximation or return theorem for varying parameters in this construction.

## The swap and rectangle estimates

These are consequences of the metric and relative-law hypotheses in [OpenAI, Adelic comparison, §§H3c–d](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14500-L14596). No integration on an infinite-dimensional state space is needed for the deductions below.

* For a relative law $P$, write $F_P(s)=\mathbb E_P(|x|-s)_+$ and $B_P(s)=\mathbb E_P(|x|-s)_+^2$. The [first difference of $B_P$](../ZilberPink/RectangleResidual.lean) over an interval of length $h$ differs from $-2hF_P(s)$ by at most $h^2$. [Subdivision](../ZilberPink/RectangleSubdivision.lean) integrates the inequalities $F_P(s+t)\le F_Q(s)+F_R(t)$ without differentiating the laws.
* The [anchored estimate](../ZilberPink/RectangleGap.lean) compares $B_P(0)-B_Q(0)$ before and after moving a state. At a fixed threshold the change is bounded in terms of the first absolute moment of the motion. Above the threshold the two tails are subtracted first. The [resulting limit](../ZilberPink/RectangleAnchored.lean) needs bounded second moments for the four sides and small quadratic tails for the law $R$ comparing the reference states. There is no small-tail assumption on the moving state. The [swap inequality](../ZilberPink/RectangleSwap.lean) also uses small tails for the baseline motion, a limiting isometry, the product rule and a lower bound on the reading displacement.
* In the equality case the four vertices have the distances of a square. For the [extension at twice the amplitude](../ZilberPink/RectangleDiagonal.lean), the two diagonals share their midpoint. Apply the midpoint inequality there to the doubled reading $q$. It gives $d(u,q)^2\ge 4a^2$ where $u$ is the image of the external reading. Thus the joint state $p$ is a midpoint of $u,q$. Its midpoint inequality gives the lower bound in (H5). The [upper bound](../ZilberPink/RectangleDistance.lean) follows from the triangle inequality. The result allows $a=0$ and any $H>1$.
* For [two readings](../ZilberPink/RectangleNested.lean), the main displacement gives a lower bound. When that displacement vanishes, the excess is at most $J^2 a^2/(H-1)$. The [experiment](../ZilberPink/RectangleExperiment.lean) takes $J=2$, $H=1+4d$ and keeps the tangent, calibration, volume, entropy and tail inputs explicit.

On a fixed projected arithmetic curve the [discrepancy data](../ZilberPink/ArithmeticPacketTest.lean) include actual covers defined over the respective marking fields. [An infinite trace orbit supplies these data](../ZilberPink/ArithmeticPacketExistence.lean) along any ultrafilter tending to infinity. [The entropy lower bound rules out the experiment](../ZilberPink/RectangleObstruction.lean) on such data. Therefore the [assertion that every discrepancy admits the experiment](../ZilberPink/ArithmeticPacketComparison.lean) is **equivalent to finite orbit**. Under finite orbit its domain is empty. The substantive open task is to construct the measurements and control their limits on the two embeddings using their arithmetic and Hodge data, independently of whether the word has a discrepancy.

## A test using one upper digit

[The word frame](../ZilberPink/GateTransportFrame.lean) retains the integral order of the variation and its marked trace system. It [exists](../ZilberPink/GateTransportExistence.lean) for every positive rank on the pointed algebraic curve, **before any orbit hypothesis**. Fix an admissible positive $\theta$, let $s=\lfloor\theta\log_2 k\rfloor$ and take $s\le t\le s+c_0$, where $c_0$ is the valuation of the Gram determinant. The [mass bound](../ZilberPink/GateTransportWeight.lean) is uniform throughout this range and allows coincident packets.

[DigitTransport](../ZilberPink/GateTransportBand.lean) requests measurements and a nested experiment for the finite set of words and **all** substitutions, including the identity. It is [sufficient for finite trace orbit](../ZilberPink/GateTransportSuffices.lean), hence for the split arithmetic extension when applied to the moving adjoint. No discrepancy is assumed in this test. Its lower observation is a measured shear displacement. The following argument for this shear avoids the full tangent entropy inequality of [ADC §H3b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14318-L14402).

1. At a first difference, the distinguished shear coefficient is $c+2^t u$ modulo $2^{t+s}$, with $c$ a fixed integer and $u$ odd. Subtract $c$ on both real copies. The [unread string](../ZilberPink/GateUniformDigit.lean) splits bijectively into a quotient and one uniform transformed $s$-bit digit independent of the entire original upper reading. The [inverse shear](../ZilberPink/GateUniformShear.lean) gives the reverse independence.
2. The [metric test](../ZilberPink/GateReadingDistance.lean) requires the nested and independent distance rules and the ambiguity bound of [ADC (D1)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7743-L7764), in entropy units. The diagonal inequality applied to the crossed full and partial readings gives squared displacement at least $2s\log 2$ for the corrected shear.
3. Restoring $c$ costs [at most $2\log(|c|+1)$](../ZilberPink/GateScalarEntropy.lean) in either conditional entropy. The [uncorrected square](../ZilberPink/GateReadingDefect.lean) is therefore at least $\frac32 s\log 2-24\log(|c|+1)$. Its leading coefficient exceeds the coefficient $1$ of the comparison upper bound. [Recovery of the rectangle distance](../ZilberPink/GateTangentRatio.lean) forces $s/\log k$ to tend to zero, contradicting this choice of width.

The combinatorial independence and ambiguity bounds are unconditional. The existence of the metric readings, their relation to the tangent and calibration observations, and agreement of the volume tests for these arithmetic operands remain open.

## Relative laws from a lattice valuation

[ADC §B3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2347-L2561) constructs a distance on bounded presentations from normalized log volume. It discusses Cornut’s metric on real filtrations, the result of Birkhoff and Dedekind on two chains, and the use of sorting and interpolation in earlier work. The following Lean argument proves the midpoint and probability-law statements under the [shift and valuation rules](../ZilberPink/VolumeLattice.lean). It does not assume distributivity, modularity, finite length, or strict separation by volume. It allows zero distances between labels.

Let $v$ be the increasing valuation and $a[s]$ the shift, adding $s$ to volume. Any two points are comparable after a sufficiently large shift. Put $F_{ab}(s)=v(a[s]\vee b)-v(a[s])$ and $U_{ab}(s)=2\int_s^\infty F_{ab}(t)\,dt$. This integral has a finite upper cutoff. The normalization and reflection relation give a symmetric square $E(a,b)=U_{ab}(0)+U_{ba}(0)$.

* Splitting the integration scale and optimizing gives the [triangle inequality](../ZilberPink/VolumeMetric.lean) for $\sqrt E$ without coupling measures. The square satisfies an [exact shift identity](../ZilberPink/VolumeQuadratic.lean) and is [submodular](../ZilberPink/VolumeSubmodular.lean) in either argument.
* Approximate a midpoint by two grids of joins of $a[t]\wedge b[-t]$. For spacing $h$ and range $[-R-h,R]$, the [sum of the two squares to $z$](../ZilberPink/VolumeGridEnds.lean) is at most $E(a,z)+E(b,z)-E(a,b)/2+2h(v(z)-v(a)+R)+h^2$. The estimate comes from telescoping the even and odd grids together. Two simultaneous tests give a [weighted four-point inequality](../ZilberPink/MidpointWeight.lean) and arbitrarily small midpoint defects. This proves the [midpoint inequality on the metric completion](../ZilberPink/VolumeCompletion.lean).
* The strict upper tail is the supremum of the [dyadic difference quotients](../ZilberPink/VolumeUpperTail.lean) of $-F$. Its complement is the distribution function of a [Stieltjes probability measure](../ZilberPink/VolumeStieltjes.lean) of bounded support. A [telescoping estimate](../ZilberPink/VolumeTestStep.lean) identifies the forward excess integral with $F_{ab}$. The [backward integral and mean](../ZilberPink/VolumeLawTests.lean) are $F_{ba}$ and $v(b)-v(a)$. The [second moment](../ZilberPink/VolumeLawSquare.lean) equals $E(a,b)$. The law is [unique](../ZilberPink/RelativeUnique.lean).

In a [pointed ultralimit](../ZilberPink/MetricFamily.lean) of such lattices, Lean proves [the swap inequality](../ZilberPink/MetricVolumeSwap.lean) whenever a positive radius tends to zero, the displacement and product assumptions hold, the indicated gaps vanish and the two reference laws have small quadratic tails. A [threshold split](../ZilberPink/RelativeTailSplit.lean) bounds the tail above $4L$ by eight times the sum of two tails above $L$. [Bounded support](../ZilberPink/RelativeTailExponential.lean) and [Gaussian laws](../ZilberPink/RelativeTailGaussian.lean) with bounded means and variances supply two starting cases from [ADC’s tail argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14264-L14311).

The construction starts with a valuation and ordered shifts. It does not prove that local thermal functionals on the arithmetic operands produce that structure. [Completion of the laws](../ZilberPink/VolumeLawsComplete.lean) gives an extension with exact second moments, reversal and the directed triangle inequalities. Chebyshev’s bound gives weak compactness along a convergent sequence of pairs. The triangle inequalities applied through a fixed approximating pair give uniform quadratic tails, ruling out loss of second moment. Real positive-part tests determine the law and give uniqueness. This statement uses no Wasserstein topology. The [swap theorem](../ZilberPink/MetricCompleteSwap.lean) applies to these completed spaces.

[Dyadic midpoint rescaling](../ZilberPink/TangentLimit.lean) gives a distance limit and a realization of that limit in a pointed ultralimit. Under an [order bound on the difference of two actions](../ZilberPink/VolumePerturbation.lean), those actions agree on a band about the origin. Repeated halving of ordered bounds and density show that each dyadic direction has the same image under the two actions. The actual endpoint separation therefore dominates the ideal tangent separation. This is the part of ADC §H3b used in the trace test.

[Reading planes](../ZilberPink/ReadingPlane.lean) prescribe Euclidean distances for independent uniform coordinates. [Refinement distances](../ZilberPink/ReadingRefinement.lean) imply the two-sided entropy estimate of ADC (D1) by the triangle inequality. [The separation estimate](../ZilberPink/ReadingTangentLower.lean) then applies to the perturbed shear. The construction of these planes and refinements on arithmetic operands, the order estimate for arithmetic errors and the Hodge data entering the experiment are open.

## Mean absolute error of a constant matrix test

[Appendix A of the manuscript](../../main.tex) uses [OpenAI, Adelic comparison, §§A9–A10](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1839-L2011). For a matrix of $q$ blocks of $d$ rows, with distinct identity pivot columns, [§A.1's conclusion](../ZilberPink/ThermalMean.lean) follows from [specified prices](../ZilberPink/ThermalPrices.lean), [box measurements](../ZilberPink/ThermalConstant.lean) and hub bounds. The normalized local values converge pointwise to $V$. There is one real center $E$ such that, for every $g>0$,
$$
\mathbb E_\infty |V-E|
\le 2\tau\bar b+\tfrac12\tau\log q+2g c_f+
                   (\log 2)\tau^2\log d/(2g).
$$
The expectation samples all infinite places and their local functionals. The budget $\bar b$ includes finite places.

* [Matrix powers](../ZilberPink/ThermalMatrices.lean) split by flag counts. Scoring each column by a real exponential scales each sector by one scalar. [Local projection and exponential addition](../ZilberPink/ThermalLocal.lean) bound the error from taking a maximum. [Pigeonhole counting](../ZilberPink/ThermalPivots.lean) supplies a pivot sector with the required entropy. Lean uses the [supremum over all positive powers and nonzero sectors](../ZilberPink/ThermalSpectrum.lean) at each hub, then the infimum over hubs. This proves the existence of a common center. For geometric prices of a [placed constant matrix](ADELIC-SPECTRUM.md#geometric-costs-of-matrix-sectors), the suprema at fixed lengths converge to this all-length supremum. The resulting center agrees with the manuscript’s limsup definition.
* The [Frobenius bound](../ZilberPink/ThermalFrobenius.lean) uses a squared operator norm estimate and the row count. The [one-bit operation](../ZilberPink/ThermalRecovery.lean) has squared norm $1/2$ and permits exact recovery with exchanged ports. The sign matrix has integral [Smith form and dyadic cost](../ZilberPink/ThermalBit.lean). [Lattice box matching](../ZilberPink/ThermalBox.lean) and [padding](../ZilberPink/ThermalPadding.lean) give the densities of matched and unused bits for arbitrary positive dimensions. The [price inequalities](../ZilberPink/ThermalMeasured.lean) imply the [bridge estimate](../ZilberPink/ThermalChain.lean). Its $\tau\log(d)/2$ cancels the ordinary dimension term in the [mean shortfall](../ZilberPink/ThermalShortfall.lean). Fatou's lemma gives the [absolute mean and its integrability](../ZilberPink/ThermalVolume.lean).
* [Two dimension budgets](../ZilberPink/ThermalCloud.lean) allow a fixed offset and a logarithmic mode cost. The bridge uses all ordinary bits. The [bound on the center](../ZilberPink/ThermalGathering.lean) charges the quadratic transport cost only to bits off the horizontal axis. At $g=\sqrt{M+r}$ the [packet bound](../ZilberPink/ThermalScale.lean), in signal units, is at most a fixed multiple of $\sqrt{M+r}/(\delta k\sqrt r)+\eta(1+h+M)/(\delta k)$.
* Given the normalized infinite-place weights, embeddings with the same orientation of $i$ give [place mass twice their embedding fraction](../ZilberPink/ThermalPlaces.lean). Conditional weights on a packet are uniform. [Representatives](../ZilberPink/ThermalPackets.lean) can be chosen to realize both packets and extended to complex field automorphisms. [The sample](../ZilberPink/ThermalExperiment.lean) uses one pair from the conditioned spaces for all tests and replicas. [Selection](../ZilberPink/ThermalSelection.lean) assumes $(1+h+M)/(\delta k)\to0$, eventual bounds on the flag count, dimension, slope and signal scale, and the template events of limiting probability one. It proves the small-means condition and simultaneous selection. The scale threshold is uniform in the replica. The cloud threshold and price offsets can depend on the replica. [The estimate for arbitrary couplings](../ZilberPink/ThermalTrials.lean) uses only the marginal laws.

The existence of ADC's stationary tensor prices remains open in this development. Given a modular family on the Euclidean plane, [the geometric price construction](../ZilberPink/Spectrum/Displacement.lean) supplies the hub, upper, pivot and translation bounds for a constant pivot matrix. The plane remains to be constructed. Local transport, projection, pivot, tensor and ordinary sum rules, integrability, norm comparison and the measured box costs for the adelic bridge still require proofs. The [finite arithmetic programs](ARITHMETIC-JETS.md) realize individual readings and supply the height slopes, pivot blocks and operator bounds for their row matrices. The template probabilities and recovery of distances from volumes remain open.

### One arithmetic frame for all permutation registers

[Appendix A.2 of the manuscript](../../main.tex#L5969) uses the transport construction in [ADC §H4a](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14730). [`exists_normal_frame`](../ZilberPink/ArithmeticFrameExistence.lean) starts with any surjection from the fundamental group of a plane with finitely many algebraic punctures to a finite group $G$. It produces a connected arithmetic covering model, a free fiberwise transitive deck action, and a normalized frame $F$ in the complex group algebra. A loop with image $g$ takes the chosen lift to its translate by $g^{-1}$. The frame satisfies $F(gx)=gF(x)$, has a two-sided inverse, and acts by $1$ in the trivial representation. [`Deck.normalized_frame`](../ZilberPink/ArithmeticFrameNormalized.lean) works directly on a supplied connected arithmetic model with such a deck action.

The proof follows the splitting and principal ideal domain argument of ADC. [Interpolation on each orbit](../ZilberPink/ArithmeticFrameMonomials.lean) and averaging produce families of equivariant columns and dual rows of full rank. Their pairings descend to polynomials in the plane parameter. [Factorization over the one-variable polynomial ring](../ZilberPink/ArithmeticFramePID.lean) gives global frame columns in each matrix factor. [The split group algebra](../ZilberPink/ArithmeticFrameAlgebra.lean) assembles these into a single frame.

[`Frame.number_field` and `Frame.polynomial_bound`](../ZilberPink/ArithmeticFrameFamily.lean) give finitely many regular quotient formulas over one number field for all coefficients of $F$ and $F^{-1}$, and a common algebraic polynomial denominator $q(t)$ whose zeros are confined to the punctures. The absolute value of each coefficient is at most $C(1+|t|)^N/|q(t)|$ on every sheet. [`Frame.bounded_registers`](../ZilberPink/ArithmeticFrameRegister.lean) gives a Euclidean operator norm bound on every compact subset of the punctured plane simultaneously for all finite permutation representations and both matrices. [`permute_nonarchimedean`](../ZilberPink/ArithmeticFrameOperator.lean) bounds the entries after applying a permutation representation over a valued field by any common bound on the group-algebra coefficients. These bounds may depend on the fixed cover and frame. The estimates below also treat transport between distinct points. The [growth in the truncation length](ARITHMETIC-JETS.md#the-bound) has an explicit slope at dyadic levels. The offsets can depend on the level.

## Remaining arithmetic estimates

To apply these results to Proposition 2.3, the following work remains. ADC and MAP refer to the source editions specified in the manuscript’s guide to the proof.

1. Extend the fixed-base pointed construction to the marked arithmetic family. Identify the arithmetic substitution action and compare it with topological monodromy. For varying parameters produce the two embedding packets on the indicated marking cover with the required masses, proximity and heights. The approximation and return estimates of MAP §§2 and 4, including Lemmas 4.1–4.2 for prescribed lifts, are external.
2. Construct the local thermal functionals and establish the inputs to the mean absolute error estimate, including the bridge of ADC Proposition A.12. Verify the flags and placements for the two experiments, their template probabilities and the interpretation of their limits.
3. Construct and calibrate the Hodge field of ADC Theorems E.15 and G.12. Control leakage under the change of curve and the assembled gates, and bound the explicit relative-law tails. Prove the tangent estimates and realize the limit spaces, relative laws, distances and vanishing gaps required to use Lemma H.6 and Proposition H.7 of ADC. Shannon entropy alone does not give either bound for thermal states.
4. Identify when the fixed-group hypothesis holds in the fully separated parameter case. Finite arithmetic orbit on a general base is not a conclusion of these modules.

### Cauchy transport and finite places

[ADC §§H4a–H4b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14769) supply the jet-transport formula used in [Appendix A.2](../../main.tex#L5969). [`Frame.cauchyTransport_apply`](../ZilberPink/FrameTaylorTransport.lean) verifies the formula for any two lifts with respective plane parameters $p,q$. It writes the input polynomial in the global frame by multiplying by $F^{-1}$ and retaining its first $d$ Taylor coefficients at $p$. It multiplies this polynomial by $F$ in the flat chart at $q$, keeps the first $l$ terms there, and translates the result back to powers of $z-p$ truncated to length $d$. The [translation matrices](../ZilberPink/FrameTaylorTruncation.lean) involve binomial coefficients and nonnegative powers of the differences. In particular, the formula also works at coincident parameters.

Fix the arithmetic frame and any finite set of algebraic parameters. [`Frame.transport_denominator`](../ZilberPink/FrameTaylorTransport.lean) supplies a single number field $L$ and positive integer $N$ such that every entry of every resulting operator belongs to $L$ and becomes an algebraic integer after multiplication by $N^{2(d+l)}$. The choice works simultaneously for every pair of lifts over the prescribed parameters, all finite permutation registers, and all $d,l$. At each finite place $v$ the entries are bounded by $|N|_v^{-2(d+l)}$. Only finitely many places can have $|N|_v\ne 1$. No quantitative bound on $N$ as the parameter set or level varies is asserted.

The denominator estimate uses an elementary proof of the [simple-root case of Eisenstein’s theorem on algebraic power series](../ZilberPink/FrameTaylorImplicit.lean). Recentering gives an equation $u=tP(t,u)+u^2R(t,u)$. After rescaling, convolution determines each new integral Taylor coefficient from earlier ones. [A polynomial separating a selected lift](../ZilberPink/FrameTaylorRoot.lean) removes possible collisions among sheet values. [`Regular.eisenstein`](../ZilberPink/FrameTaylorLocal.lean) then applies to every regular scalar on an arithmetic finite covering model, including disconnected covers. [`uniform_taylor`](../ZilberPink/FrameTaylorCenters.lean) takes finitely many functions and all lifts of finitely many algebraic centers. In every local inverse branch, the order-$j$ Taylor coefficient, including division by $j!$, has denominator dividing $N^{j+1}$. These results alone give no estimate on leakage between distant points.

### Accuracy along short paths

[`uniform_short_paths`](../ZilberPink/CauchyJetPaths.lean) proves the short-path estimate of [ADC §H4a](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14807). Fix the punctured plane and a compact subset $K$ of it. There are $\delta>0$ and an integer $m>0$ that work for every connected arithmetic finite covering model with a finite deck group acting freely and transitively on each fiber. Fix any arithmetic frame on that model. There is a constant $C\ge0$ such that, for every finite permutation register and every lifted path whose endpoint projects to $q\in K$ and whose entire projection lies within $\delta$ of $q$, the Cauchy transport of lengths $d,md$ differs from the identity by at most $C2^{-d}$ in Euclidean operator norm. The identity compares flat coordinates along this lift. The disk radius and length ratio are independent of the level when the punctures and compact set stay fixed. The prefactor may depend on the cover and frame.

The proof follows the Cauchy estimates in ADC. On a common chart containing the closed disk of radius $r$ at $q$, suppose $|p-q|\le r/4$, both frame matrices have operator norm at most $M$ on the required disks, and $R\ge\max(1,2r,4/r)$. [The error with arbitrary second length $l$](../ZilberPink/CauchyJetEstimate.lean) is at most $2M^2(2R)^{4d}2^{-l}$ times the norm of the input. [Choosing $(2R)^4 2^{-m}\le1/2$](../ZilberPink/CauchyJetDecay.lean) gives exponential decay. The proof applies [the Banach-valued Taylor remainder bound](../ZilberPink/CauchyJetTail.lean) directly to vectors, so the size of the register contributes no factor.

The global [section numerator](../ZilberPink/CauchyJetSection.lean) is equivariant, holomorphic, and polynomially bounded in the plane parameter. Dividing by $(z-p)^d$ gives [the prescribed principal part](../ZilberPink/CauchyJetPrincipal.lean). The jet at the second lift recovers the Cauchy operator. [Changing either lift](../ZilberPink/CauchyJetRelabel.lean) relabels its register, and the construction [commutes with restriction along an equivariant map](../ZilberPink/CauchyJetNatural.lean). For the normalized frame it is [exact on invariant input coefficients](../ZilberPink/CauchyJetFixed.lean) whenever $d\le l$. These results leave open the leakage estimate for distant points in ADC §H4b.

### Products and the doubled operator

[CauchyGateMatrix](../ZilberPink/CauchyGateMatrix.lean) verifies the doubled matrix in [ADC §H4d](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15005). For any square matrices $A,B$ of the same size over a commutative ring, the matrix

$$
U=\begin{pmatrix}2A-ABA&AB-1\\1-BA&B\end{pmatrix}
$$

has determinant one. Its inverse exchanges the two rows and the two columns of blocks simultaneously. Neither input has to be invertible.

[A step](../ZilberPink/CauchyGateSteps.lean) is a permutation of the labels or a Cauchy transport between specified lifts. Its ideal action is the permutation or the identity in the coordinates of the lifted path. Matrices act on column vectors, so the last entry of the list acts first. The estimates apply to any such lists. To model a particular loop one must choose the endpoint identifications consistently.

Fix a compact subset of the punctured plane. [The short-path theorem for products](../ZilberPink/CauchyGatePaths.lean) chooses a projected path radius and a second jet length $md$ before the covering and frame. A path must end over this compact set and stay within the chosen radius of the projection of its endpoint. At a fixed connected arithmetic covering and frame, a product of $k$ short steps has Euclidean operator error at most $(C^k-1)2^{-d}$, with $C\ge 1$ independent of the register. Given two lists of at most $k$ steps with inverse ideal permutations, [the doubled operator and its inverse](../ZilberPink/CauchyGateEstimate.lean) have errors bounded by

$$
\big[3(C^k-1)+2(C^{2k}-1)+(C^{3k}-1)\big]2^{-d}.
$$

[Convergence](../ZilberPink/CauchyGateConvergence.lean) holds even when the finite register and the two lists vary with $d$. Both errors and both unscaled logarithmic norms tend to zero.

For arbitrary centers in a fixed compact subset of the punctured plane, [the absolute logarithmic norms](../ZilberPink/CauchyGateGrowth.lean) are at most $\log 8+3k[E+(4d+2l)C']$. The two jet lengths are $d,l$. The constant $C'$ depends only on the compact set and punctures. The intercept $E$ may depend on the frame and cover. For a fixed finite set of algebraic centers, [the arithmetic bound](../ZilberPink/CauchyGateArithmetic.lean) gives a number field and an integer $N>0$ such that $N^{6(d+l)k}$ clears every entry of $U$ and its inverse into the ring of integers. These two bounds need neither shortness nor inverse ideal permutations. They establish neither the leakage estimate in §H4b nor invariance of the assigned states.

### Conjugating the arithmetic operators

[Every coordinate presentation](../ZilberPink/FrameConjugateExistence.lean) of a finite covering of a punctured line has a conjugate presentation under each field automorphism of $\mathbb C$. The punctures may move. [Conjugation respects path components](../ZilberPink/FrameConjugateComponents.lean). The proof uses polynomial interpolation of indicators of open and closed subsets. It does not require continuity of the field automorphism.

[The deck action](../ZilberPink/FrameConjugateModel.lean) and [the arithmetic frame and inverse](../ZilberPink/FrameConjugateFrame.lean) transfer to the conjugate presentation. At a lift of an algebraic parameter, the Taylor coefficients of each regular scalar function over the algebraic numbers [transform by the same automorphism](../ZilberPink/FrameConjugateCoefficients.lean). To prove this, the [simple-root argument](../ZilberPink/FrameConjugateRoot.lean) uses a triangular recurrence. [Perturbation](../ZilberPink/FrameConjugateSheets.lean) removes collisions among sheet values, and local quotients extend the result to functions with poles at the ends.

The coefficients of [each Cauchy transport](../ZilberPink/FrameConjugateTransport.lean) and [each doubled gate and inverse](../ZilberPink/FrameConjugateGates.lean) therefore conjugate exactly. A new connecting path is chosen between the conjugate lifts. Its shortness and its homotopy class are not prescribed. [Short paths of prescribed classes](ARITHMETIC-JETS.md#which-trace-is-read) are available in a marked neighborhood with common Gaussian rational vertices.

[The all-places bound](../ZilberPink/FrameConjugatePlaces.lean) applies to a connected arithmetic covering with an arithmetic frame and a finite set of algebraic parameters in the punctured plane. One number field $L$, integer $N>0$ and real number $C\ge0$ work for every permutation register, two lists with endpoints over those parameters and length at most $k$, and jet lengths $d,l$. The gate has a determinant-one matrix over $L$. At each finite place $w$, the absolute values of its entries and its inverse entries are at most $|N|_w^{-6(d+l)k}$, which is one outside a fixed finite set of places. At each embedding $L\to\mathbb C$, the absolute logarithms of their Euclidean operator norms are at most $\log 8 + 3k(1+4d+2l)C$. This gives growth bounds for the operators of [ADC §H4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14719). These constants can depend on the cover, frame and parameter set. The theorem gives no leakage or transport-energy bound at conjugate places. [The refined arithmetic estimate](ARITHMETIC-JETS.md#the-bound) separates the fixed costs from a normalized slope controlled by the level and heights.

### Finite Euclidean leakage and changes of modes

This part studies the finite Euclidean version of [ADC §§C12 and H4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7154). A register of dimension $r$ carries an ellipsoid $X$ given by an invertible complex matrix. Its covariance is $XX^*$. For a rectangular operator $T$ from $X$ to $Y$, set $W=Y^{-1}TX$. The [unnormalized leak](../ZilberPink/GramLeakEllipsoid.lean) is $\frac12\log\det(1+WW^*)$. This is the increase in log volume when the columns of $TX$ are adjoined to those of $Y$. It exceeds the [sum of positive singular logarithms](../ZilberPink/GramLeakSpectrum.lean) of $W$ by at most $\frac12\log 2$ times the output dimension. It is [subadditive under composition](../ZilberPink/GramLeakComposition.lean). At a common state the forward and inverse leaks agree for determinant-one gates. Even the identity has positive leak in positive dimension.

The [circle operator](../ZilberPink/GramLeakCircle.lean) takes the $d$ principal-part coefficients in the coordinate $(z-p)/s$ to $l$ Taylor coefficients of the [actual meromorphic section](../ZilberPink/CauchyJetPrincipal.lean) in $(z-q)/t$. The [norm bound](../ZilberPink/GramLeakCircleGrowth.lean) is $B R_0^{6d+7l}$ for centers in a compact subset of the punctured plane, a positive lower bound on their separation and an upper bound on the two radii. The exponential rate is independent of the covering and both constants are independent of the register.

Suppose $l=md$, $d,m,r,\lambda>0$, $p\ne q$, $s,t\ne0$, and $R\ge\max(1,|q-p|,|s|^{-1},|t|^{-1})$. If $\lambda^2$ times the leak of the circle operator is at most $rJ$, then [conversion to Cauchy transport](../ZilberPink/GramLeakUnits.lean) bounds its leak times $\lambda/(dr)$ by

$$
      E=\frac{J}{\lambda d}+12m^2\log(4R)\,\lambda d.

$$
The proof [factors the conversion](../ZilberPink/GramLeakCalibration.lean) into two scalings, multiplication by $(z-p)^d$ and a polynomial translation with truncation. For two lists of lengths $v,w$ starting and ending at the same register state, impose this circle test on path steps and bound the register leak times $\lambda/r$ by $J/(\lambda d)$ at [explicit relabelings](../ZilberPink/GramLeakLetter.lean). The [doubled gate and its inverse](../ZilberPink/GramLeakStability.lean) then have equal leaks. Each multiplied by $\lambda/(dr)$ is at most $(2v+w)E+11\lambda\log(3)/2$. This holds even at places where the paths are long.

When the two words have inverse ideal permutations and every path is short, the [finite invariance estimate](../ZilberPink/GramLeakCriterion.lean) bounds the two-way positive singular logarithms of the ideal register action. For words of length at most $k$, their sum times $\lambda/r$ is at most $3kE+C\lambda+2\lambda\,\mathrm{tails}(X,d\log(2)/2)/r$. [The tails](../ZilberPink/GramLeakPerturbation.lean) are the total excess of the singular logarithms of the initial frame and its inverse above the indicated threshold. A second-moment bound suffices to control them. The truncation ratio and shortness radius depend on the punctures and compact region. The constant $C$ may also depend on the covering, arithmetic frame and word-length bound. The [parallel-state identity](../ZilberPink/GramLeakParallel.lean) holds whenever the covariance commutes with all deck permutations and explicit relabelings.

These calculations prove the finite Euclidean coordinate conversion and gate composition in [ADC §H4b–d](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14830). Here $J$ is a bound on a particular operator. Its comparison with the degree-normalized boundary transport energy in [ADC (C7)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7230) remains to be formalized. The theorem does not construct states in the completed replica spaces or transfer such comparisons across places.

### An estimate from ordinary Hermitian energy

The [Hermitian field estimate](../ZilberPink/GramFieldTransport.lean) is independent of the circle test. Fix a connected finite regular covering of the punctured plane with an arithmetic frame, and a compact set of allowed base parameters. Let $H$ be an equivariant $C^1$ Hermitian metric in a permutation register of dimension $r$. Write $E$ for the integral over the base of its [Cartan energy density](../ZilberPink/YHGradient.lean). Assume this density is integrable and the metric is constant on two fixed neighborhoods of lifts $x,y$, with respective unit balls $X,Y$. Then the leak of Cauchy transport, divided by $dr$ when $d,r>0$, is bounded by $L\sqrt{E}+B+(4d+2l)C$. The proof compares [disk averages](../ZilberPink/GramFieldScalar.lean) of log norms, bounds the [expansion of each deck permutation](../ZilberPink/GramFieldOrbit.lean), and reads the group-algebra coefficients of the operator in the [regular permutation representation](../ZilberPink/GramLeakRegular.lean). The [gate estimate](../ZilberPink/GramFieldGate.lean) requires only one constant neighborhood. Its explicit changes of labels must come from the deck group. No shortness or assumption on the correspondence between the two words is needed.

Here $C$ depends only on the punctures and compact set, $B$ can also depend on the cover and arithmetic frame, and $L$ depends on the cover and chosen neighborhoods. The bound uses the ordinary Hermitian Dirichlet integral of a supplied metric with the specified constants. It gives no uniform estimate for growing covering degree or shrinking neighborhoods.

### Hermitian energy per register dimension

An independent finite-dimensional argument improves the dependence on the dimension in the preceding ordinary-energy bounds. Write $H$ for the $C^1$ equivariant Hermitian metric, $r$ for the register dimension, and $E$ for the integral of its Dirichlet density on the punctured plane. The density must be integrable. On the specified neighborhoods of the lifted centers the metric must be constant and equal to $(XX^*)^{-1}$ for the corresponding ellipsoid $X$.

For every constant positive semidefinite matrix $B$, [Jacobi’s formula](../ZilberPink/GramVolumeJacobi.lean) and the [gradient bound](../ZilberPink/GramVolumeGradient.lean) give

$$
  \left\|D\left(\tfrac12\log\det(H+B)\right)\right\|
       \le \sqrt{r\,\operatorname{density}(H)} .

$$
[Overlapping lifted disks](../ZilberPink/GramVolumeField.lean) thus bound endpoint differences uniformly in $B$. In a singular basis one can use $B=0$ on expanding directions and let $B$ grow on the remaining directions. These [spectral tests](../ZilberPink/GramVolumeTest.lean) recover the positive singular logarithms with arbitrarily small total error. The [two-way displacement](../ZilberPink/GramVolumeDisplacement.lean) of any deck permutation at $X$ is at most $L\sqrt{r E}$, where $L$ may depend on the connected regular covering and the chosen neighborhood. There is no additive term in this displacement bound.

For the actual operators, [summing the deck translates](../ZilberPink/GramVolumeAnchor.lean) of $XX^*$ gives an auxiliary ellipsoid with invariant covariance. [Changing to and from this ellipsoid](../ZilberPink/GramVolumeBridge.lean) costs only once for the entire operator. For $r,d>0$, centers in a fixed compact subset of the punctured plane, and registers carrying permutation representations of the finite deck group, this gives the following bounds.

* The leak of [Cauchy transport](../ZilberPink/GramVolumeTransport.lean) divided by $dr$ is at most $L\sqrt{E/r}+B+(4d+2l)C$.
* For distinct centers with a fixed lower separation bound, bounded coordinate radii and $d\le l$, the leak of the [meromorphic circle operator](../ZilberPink/GramVolumeMeromorphic.lean) divided by $lr$ is at most $L\sqrt{E/r}+B+(6d+7l)C$.
* For two words of length at most $k$ with explicit relabelings in the deck image, the common forward and inverse leak of the [doubled gate](../ZilberPink/GramVolumeGate.lean) at the repeated initial ellipsoid, divided by $2dr$, is at most

$$
    L\sqrt{E/r} + (1+k)B + 3k(4d+2l)C .

$$
Thus both normalized leaks multiplied by $a\ge0$ [tend to zero](../ZilberPink/GramVolumeDecay.lean) if $a(1+k)(1+d+l)\to0$ and $a^2 E/r\to0$, for one covering, arithmetic frame and neighborhood. Neither short paths nor accurate inverse words are required here. In each bound $C$ depends only on the punctures and the compact region, with the separation and radii allowed for the circle operator. $B$ can also depend on the covering and arithmetic frame. $L$ can depend on the covering and the chosen neighborhoods, and is independent of the word lengths, register, modes and field.

There is also a version allowing the covering to vary. Fix a based punctured plane, a neighborhood of the constant path in its universal cover, and a finite alphabet of loops. Require the metric to equal the prescribed matrix on the image of this neighborhood under path lifting from the chosen point. For any word $v$, the displacement of the permutation associated to its [lifted endpoint](../ZilberPink/GramVolumeMonodromy.lean) is at most $|v| L\sqrt{rE}$, with $L$ chosen before the covering. A [generating alphabet](../ZilberPink/GramVolumeShortWord.lean) reaches any point of a fiber of size $e$ in fewer than $e$ steps. For arbitrary doubled gates with relabelings from the deck group, [the absolute difference](../ZilberPink/GramVolumeComparison.lean) between the leak at the repeated $X$ and the leak at the ordinary Euclidean ball, divided by $2dr$, is at most

$$
       (1+e)\,\log(2)/2 + e^2 L\sqrt{E/r}.

$$
Here $L$ depends only on the based punctured plane and fixed neighborhood. This comparison does not bound the ordinary leak uniformly across arbitrary frames.

These are estimates for ordinary Hermitian fields and finite Euclidean states. They do not prove the [meromorphic transport inequality (C7)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7230) in ADC’s limiting spaces. Uniform bounds for shrinking neighborhoods, construction of the required fields from arithmetic data, and comparison with the degree-normalized limiting transport energy remain open in this argument.

### Shrinking disks and the Dirichlet infimum

The estimates above can be sharpened to track a shrinking neighborhood. Fix a closed Euclidean disk $A$ of positive radius centered at the marked point and contained in the punctured plane. Let $A_j$ have the same center and radius $2^{-j}\operatorname{rad}(A)$. The covering degree $e$, label dimension $r$, arithmetic frame and depth $j$ can all vary. [Control](../ZilberPink/GramRadiusField.lean) with error $c$ requires that, for every lifted disk and every constant positive semidefinite matrix $B$, the oscillation from the center of $\frac12\log\det(H+B)$ on $A_j$ is at most $c$. Two [sufficient conditions](../ZilberPink/GramRadiusDensity.lean) are available.

* If the field is constant on $A_j$ in one lift then $c=0$ works.
* If $j>0$ and the base density of $H$ is at most $b$ on $A_j$, one can take $c=2^{-j}\operatorname{rad}(A)\sqrt{rb}$.

For an ordinary $C^1$ metric with integrable density of integral $E$, the [nested disk inequality](../ZilberPink/GramRadiusNested.lean) bounds the difference between the means on $A$ and $A_j$ by $64\sqrt{(j+1)rE}$, uniformly in the test matrix. The proof uses the [quadratic deficit](../ZilberPink/GramRadiusMoment.lean) between consecutive disks. For a fixed finite alphabet of loops the [displacement of a word](../ZilberPink/GramRadiusMonodromy.lean) of length $m$ is at most $(mL+256\sqrt{j+1})\sqrt{rE}+4c$. The dependence on $j$ occurs only at the two ends.

For the operators one can obtain linear dependence on the degree. Choose a finite generating alphabet. Its action on a fiber is transitive. [Contracting a spanning tree](../ZilberPink/GramRadiusTree.lean) bounds the change in log determinant when all the precision matrices $H$ of that fiber are replaced by copies of the one at the marked lift. A positive weight on a contracted vertex can be absorbed by rescaling the auxiliary test matrix. The [sum of precision matrices](../ZilberPink/GramRadiusAnchor.lean) defines an invariant norm. The sum of the costs of changing to this norm and back is [at most](../ZilberPink/GramRadiusInvariant.lean)

$$
  F(e,j,r,E,c)=
   \tfrac{r}{2}\log(2(1+e))+
   e\big[(L+128\sqrt{j+1})\sqrt{rE}+2c\big],

$$
where $L$ depends only on the punctured plane and the original marked disk. The [absolute change in leak](../ZilberPink/GramRadiusGate.lean) of the actual doubled gate, from the Euclidean ball to the repeated marked ellipsoid, is at most $2dF$. Forward and inverse leaks agree. Relabelings must be in the deck image. Gate paths, lengths and truncations are unrestricted. A [separate bound](../ZilberPink/GramRadiusRelabel.lean) allows arbitrary relabelings, charging their one-way positive singular logarithms at the marked ellipsoid and charging the change of norm on each path step.

On a compact part of the punctured plane, the [short-path estimate](../ZilberPink/GramRadiusShort.lean) chooses a uniform shortness radius and a mode ratio $m$. If all continuations are short, relabelings belong to the deck image and $l=md$, then the common leak divided by $2dr$ for $d,r>0$ is at most $(1+k)B+F/r$ for words of length at most $k$. Here $B$ may depend on the arithmetic frame and covering. There is no residual growth with $d$ or requirement that the intended permutations be inverse.

For a second fixed disk and prescribed ellipsoid with depth $k$ and error $b'$, [the two-center comparison](../ZilberPink/GramRadiusTransport.lean) adds

$$
   G=\big[L'+64(\sqrt{j+1}+\sqrt{k+1})\big]\sqrt{rE}+c+b',

$$
where $L'$ can depend on both original disks. The leak is at most its ordinary Euclidean value plus $d(F+G)$ for Cauchy transport and $\max(d,l)(F+G)$ for the meromorphic circle operator. The expansion centers of the operators may differ from the centers at which the states are prescribed. Thus one can use the same state comparison when the Taylor centers move. Growth of the ordinary operators is a separate issue. For algebraic expansion centers, [the conjugate gate theorem](../ZilberPink/GramRadiusConjugate.lean) applies the same estimate to the conjugate entries of the gate and its inverse, using a separately supplied metric on the conjugate cover. No metric or path is pushed through a field automorphism.

[The Dirichlet version](../ZilberPink/GramRadiusDirichlet.lean) allows $E$ in both comparisons to be the boundary energy infimum on a compact region plus the energy of the reference metric outside it. The region must lie in the punctured plane, have frontier of area zero and have interior disjoint from the smaller disks. The [passage to the infimum](../ZilberPink/GramRadiusBoundary.lean) uses global competitors agreeing with the reference near the frontier. It needs no minimizing metric.

With $a\ge0$, $d,r>0$, the forward and inverse leaks times $a/(2dr)$ [converge to zero](../ZilberPink/GramRadiusDecay.lean) if the ordinary leak in the same units converges to zero and

$$
 a\log(2(1+e))\to0,\qquad
 (ae)^2(j+1)E/r\to0,\qquad aec/r\to0 .

$$
[An upper bound on the ordinary norm](../ZilberPink/GramRadiusOrdinary.lean) of the form $\exp N$ suffices for the ordinary leak hypothesis when $N\ge0$, $a\to0$ and $aN\to0$.

This argument uses explicit finite-dimensional Hermitian metrics. The degree loss and the ordinary operator term remain. It does not establish the degree-independent limiting calibration in [ADC (C7) and §H4b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14830) or the existence of arithmetic fields satisfying these estimates in the required range.

## A finite arithmetic test on a fixed curve

For [§§2 and 4.2](../../main.tex#L1887), fix a smooth irreducible curve with an arithmetic finite projection to a punctured plane and an algebraic mark. Use its [pointed Galois action](../ZilberPink/RiemannArithmeticProjection.lean) on the profinite completion of the classical loop group. Let $S$ be a finite alphabet generating the ordinary loop group as a monoid. For a rank-$r$ variation let $q$ be the number of **distinct group elements** represented by words of length at most $2r^2$, including the empty word.

At precision $m$, [the reduced trace field](../ZilberPink/WeilPacketField.lean) is the fixed field of the subgroup fixing the trace function modulo $2^m$. The base field is fixed by the entire pointed Galois group. Embeddings of the trace field above the marked base embedding correspond bijectively to distinct reduced translates. A lift $g$ of an embedding gives the trace of the completed integral representation after substitution by $g^{-1}$. Its reduction is independent of the lift. The [pointed system fields](../ZilberPink/GaloisPacketMarking.lean) in the earlier [trace guide](TRACE.md) use the stabilizer of more data.

At precision $m=2(q+1)n$, call an embedding successful when **each** tested residue has an integer representative of absolute value at most $2^n$. [Finite trace orbit is equivalent](../ZilberPink/WeilPacketArithmetic.lean) to a fraction at least $2^{-n}$ of successful embeddings for infinitely many $n$. On the moving system this also characterizes the specified adjoint extension on the split group. For fixed curve, mark, alphabet and rank bound the test gives the correct answer for every variation at every sufficiently large $n$. This threshold is ineffective.

[Reduction of the image algebra and Nakayama's lemma](../ZilberPink/WeilResidueAlgebra.lean) show that [short tests distinguish the entire reduced character](../ZilberPink/WeilResidueTests.lean) without precision loss. In an infinite orbit, [repeated squaring](../ZilberPink/WeilReturnDepth.lean) and the initial Gram determinant give [at least $2^m/A$ distinct reductions](../ZilberPink/WeilReturnGrowth.lean), with $A$ independent of $m$. Only $(2H+1)^q$ lists can have representatives bounded by $H$. These estimates imply the [frequency test](../ZilberPink/WeilReturnRate.lean). In a finite orbit the original integral trace alone suffices eventually.

[Passage to a larger data field](../ZilberPink/WeilPacketLift.lean) preserves a lower frequency bound. One [geometric sufficient condition](../ZilberPink/WeilPacketReturns.lean) allows an independent nearby Hodge character of fixed comparison rank for each selected embedding and tested word. For each comparison let $k$ bound the number of punctures, logarithmic configuration size and separation, and word length in an [alphabet with bounded access paths](../ZilberPink/YXGenerators.lean). [Its trace](../ZilberPink/WeilPacketGrowth.lean) has magnitude at most $2^{N(r')(k+1)^4}$ at comparison rank $r'$. A common $k$ with $(k+1)^5\le n$ suffices eventually. A [separate test on the direct image](../ZilberPink/WeilResidueArithmetic.lean) uses a positive proportion of matches to nearby Hodge traces on one fixed marked plane.

**The required arithmetic frequency or geometric residue matches have not been proved in general.** This criterion uses the digit argument of [§2](../../main.tex#L289) and elementary counting. It does not realize the thermal Hodge states of the manuscript's comparison argument, prove the transport estimates for varying parameters, or construct a filtered de Rham realization in §5.

## Arithmetic extensions on punctured spheres

### Galois translates of puncture loops

For the arithmetic comparison in [§§2 and 5](../../main.tex), [`dyadicCharacter_meridian`](../ZilberPink/InertiaTrace.lean) gives an exact equality. Let $P$ be a finite set of algebraic numbers, $x$ an algebraic mark of $\mathbb C\setminus P$, and $V$ an integral polarized variation there. For each Galois element $g$ fixing the mark and permuting $P$, take a meridian $a$ at $b$ and a meridian $d$ at $g b$. Write $\eta$ for passage to the profinite completion, $\rho$ for integral monodromy and $\chi$ for its completed 2-adic trace. Then

$$
\chi(g(\eta(a^n)))=\operatorname{tr}\rho(d^n)\quad(n\geq 0).

$$
The ordinary integer on the right has absolute value at most the rank. [`peripheral_reading`](../ZilberPink/InertiaPacket.lean) gives a single permutation of the punctures for all these readings of any one reduced character. [`Meridian`](../ZilberPink/InertiaMeridian.lean) includes infinity. The large circle there has positive orientation in the affine coordinate, hence negative orientation in the reciprocal coordinate.

Here is how the proof handles an automorphism of $\mathbb C$ that need not be continuous. Existence of a fixed sheet is equivalent to existence of a [section on a punctured end](../ZilberPink/InertiaFixed.lean). A separating coordinate satisfies a polynomial equation. After clearing poles, [successive substitutions](../ZilberPink/InertiaRoot.lean) reduce its analytic branch to a simple root. Conjugating the finite polynomial data and applying the implicit function theorem [recovers a branch](../ZilberPink/InertiaConjugate.lean). Applied to permutation actions on cosets, this proves [conjugacy to a power](../ZilberPink/InertiaProfinite.lean) in each finite quotient, with exponent prime to the order there. The proof does not identify a cyclotomic exponent. [Trace congruences and polynomial growth](../ZilberPink/InertiaFermat.lean) remove the exponent from the character. This argument alone gives no comparison on arbitrary mixed words.

### Rank two on the thrice punctured sphere

For $P=\{0,1\}$, [$a,b$ generate the loop group](../ZilberPink/FrickeGenerators.lean) and $a,b,ab$ are meridians at $1,0,\infty$. All three places are fixed. [Five traces](../ZilberPink/FrickeCharacters.lean) determine the trace on every word for invertible two-by-two matrices over an integral domain of characteristic zero. The traces of the squares determine the two determinants. The remaining traces are those of $a,b,ab$. For the classical unimodular identities see [Vogt, first part, §2](https://www.numdam.org/item/10.24033/asens.331.pdf#page=6) and [Goldman, Theorem A](https://arxiv.org/pdf/0901.1404#page=3).

Consequently [`invariant_rank_two`](../ZilberPink/FrickeHodge.lean) proves that the entire completed character is fixed. The same file gives `finite_traceOrbit_rank_two` and `hodgeReturns_rank_two`. There is no irreducibility hypothesis. On a pointed arithmetic curve projected to this plane the [pullback](../ZilberPink/FrickeProjection.lean) has finite trace orbit and satisfies the arithmetic adjoint condition for every supplied monodromy splitting. The [passage to the moving adjoint](../ZilberPink/FrickeMoving.lean) works in any rank once the original trace orbit is finite. This pullback statement by itself does not establish arithmetic comparison for unrelated systems on the covering curve.

### Ordinary rigidity implies arithmetic realization

Consider an integral polarized variation $V$ of rank $r$ on $\mathbb C\setminus P$ with algebraic punctures and an algebraic mark $x$. Let $M_b$ be its ordinary complex monodromy around $b$, including infinity. Write

$$
c_b=\operatorname{rank}_{\mathbb C}(X\mapsto M_bX-XM_b),\qquad
i(V)=2r^2-\sum_{b\in P\cup\{\infty\}}c_b.

$$
The rank is taken on all $r$-by-$r$ matrices. [`localCodimension_eq`](../ZilberPink/ScottIndex.lean) permits any choice of meridian. If the ordinary monodromy has no proper nonzero invariant complex subspace and $i(V)>0$, [`finite_traceOrbit_of_index`](../ZilberPink/ScottIndex.lean) gives a finite Galois orbit of the entire completed 2-adic character. The same file gives `hodgeReturns_of_index`. There is no premise about the arithmetic translates.

The [cut planes](../ZilberPink/ScottGenerators.lean) supply a generating tuple with product one, using the inverse orientation where needed. The partial products act on the space of linear maps between two representations. When both spaces of global intertwiners vanish, [Scott's dimension argument](../ZilberPink/ScottCircuit.lean) bounds twice the dimension of that space by the sum of the local ranks. Thus matching local similarity classes and positive index force [one global similarity](../ZilberPink/ScottRigid.lean) when the source is irreducible. See [Scott, *Matrices and cohomology*, Theorem 1](https://annals.math.princeton.edu/1977/105-3/p03) and [Katz, *Rigid Local Systems*, Theorem 1.1.2 and its proof](https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf#page=17). Lean uses the sufficient matrix criterion. It does not prove Katz's cohomological characterization or the converse.

[Quasi-unipotence and the inertia comparison](../ZilberPink/ScottMeridian.lean) give a common annihilating polynomial and bound each translated codimension by the one at the permuted puncture. [Smith normal form](../ZilberPink/ScottSimilarity.lean) gives finitely many local similarity types. The [global orbit argument](../ZilberPink/ScottOrbit.lean) therefore applies. An [abstract field embedding](../ZilberPink/ScottOrdinary.lean) transfers the ordinary irreducibility and codimension tests using integral matrices. No continuity of that embedding is used.

For the realization in [§§2 and 4](../../main.tex), [`exists_arithmeticAdjoint_of_index`](../ZilberPink/ScottRealization.lean) constructs a monodromy splitting and proves [`HasAdjoint`](../ZilberPink/ScottLine.lean). The moving adjoint extends to an open finite-index subgroup of the pointed Galois semidirect product containing the entire geometric group. On that subgroup the bracket-preserving extension is unique, continuous, takes values in the polynomial closure of the geometric image and preserves a full finitely generated 2-adic lattice. This conclusion concerns the moving adjoint. It does not give an extension of the original integral system or a filtration over a number field. The [projected curve results](../ZilberPink/ScottAdjoint.lean) apply to pullbacks of qualifying systems and to systems whose finite direct image qualifies.

### A reflection suffices in any rank

On $\mathbb C\setminus\{0,1\}$ with an algebraic mark, [`HasReflection`](../ZilberPink/ReflectionMeridian.lean) asks for one ordinary meridian matrix $B$, at any of the three punctures, with $\operatorname{rank}(B-I)\leq1$. It allows $B=I$. For every integral polarized variation satisfying this condition, [`invariant_of_reflection`](../ZilberPink/ReflectionHodge.lean) proves **equality of the entire completed character** with each Galois translate. Neither irreducibility nor positivity of the rigidity index is needed. [`exists_arithmeticAdjoint_of_reflection`](../ZilberPink/ReflectionAdjoint.lean) gives the moving adjoint realization. The same file includes the arithmetic curve results for pullbacks and qualifying direct images.

Here is the calculation. Put $R=B-I$. For every matrix $X$,

$$
RXR=\operatorname{tr}(XR)R.

$$
This [identity](../ZilberPink/ReflectionMatrix.lean) survives taking powers of $B$, conjugating and [passing to limits](../ZilberPink/ReflectionLimits.lean). The peripheral comparison gives the traces of the powers of a second generator $A$, of $B$, and of $AB$. The [recursions](../ZilberPink/ReflectionRecursion.lean) recover each $\operatorname{tr}(A^jR)$. At the first possible disagreement of degree $j>0$, the difference in the traces of $(AB)^j$ would be $j$ times that disagreement. [Characteristic zero rules this out](../ZilberPink/ReflectionMoments.lean). The contraction then reduces [positive words](../ZilberPink/ReflectionWords.lean), which are [dense](../ZilberPink/ReflectionCompact.lean) in the profinite completion.

For an example of the local rank condition in the literature, see [Beukers and Heckman, Proposition 2.10 and Theorem 3.5](https://math.uchicago.edu/~drinfeld/Hypergeometric_motives/Beukers-Heckman.pdf#page=6) on hypergeometric monodromy. The Lean argument starts with a variation and the stated local matrix condition. It does not construct a variation from a differential equation or assert integral polarizability for arbitrary hypergeometric parameters.

### Tensor subquotients and regular functions of monodromy

Let $V,W$ be two integral polarized variations, possibly of different ranks and weights, on the same smooth irreducible base. Write $\rho,\tau$ for their complex monodromy representations at one point. Take any family of automorphisms of the profinite completion of the ordinary fundamental group. Suppose the continuous dyadic character of $V$ has only finitely many distinct composites with these automorphisms.

[`finite_dyadic_of_character`](../ZilberPink/TannakianVariation.lean) gives the same finiteness for $W$ if the function $g\mapsto\operatorname{tr}\tau(g)$ is a polynomial with complex coefficients in the entries of $\rho(g)$ and $\rho(g^{-1})$. One polynomial must work for every ordinary loop. Two sufficient tests use only complex monodromy.

* [Regular factorization](../ZilberPink/TannakianRegular.lean) allows $\tau(g)=F(\rho(g))$ with entries of $F$ regular on the algebraic monodromy group of $V$. The determinant clears denominators there. This includes a regular group homomorphism.
* [Tensor subquotients](../ZilberPink/TannakianTensor.lean) allow $\tau$ to act on a quotient of an invariant subspace of any finite expression in $\rho$, its dual, trivial representations, direct sums and tensor products. The injection and projection can be arbitrary complex linear maps. No compatibility with Hodge filtrations is required. For the tensor-generator terminology see [Deligne and Milne, *Tannakian Categories*, Proposition 2.20](https://www.jmilne.org/math/xnotes/tc2018.pdf#page=25).

The [change of field](../ZilberPink/TannakianDescent.lean) uses integer-valued functions on ordinary loops and a rational linear retraction on scalars. [Continuity and density](../ZilberPink/TannakianTransport.lean) extend the resulting polynomial identity over $\mathbb Q_2$ to the completion. [Intertwiners for equal characters](../ZilberPink/TannakianOrbit.lean) give finite-dimensional spans for the translated matrix entries. Sums and products preserve this property. For the target character, [Cayley–Hamilton and separation by the trace pairing](../ZilberPink/TannakianAnnihilator.lean) then supply a common annihilating polynomial at each group element. This gives finitely many possible traces there. Finitely many evaluations determine the character in its finite-dimensional span. [The resulting equivalence](../ZilberPink/TannakianTrace.lean) requires separation by the trace pairing, which holds here for both variations.

[Arithmetic applications](../ZilberPink/TannakianAdjoint.lean) construct the target moving adjoint on an open subgroup of finite index containing the geometric group. The source can meet the positive rigidity-index and irreducibility test on an algebraically punctured line, or the reflection or rank-two test on the three-punctured sphere. A projected arithmetic curve can use any source with finite arithmetic trace orbit. These results provide additional cases of the adjoint input to [the manuscript, §§4–5](../../main.tex). They require a qualifying source and the stated relation between ordinary monodromy representations. They do not produce such a source for an arbitrary variation.

## Comparison of the trace hypotheses

### Restricting the complex test to a subgroup

For continuous substitutions, the polynomial comparison may involve several qualifying variations of different ranks and weights. It need only hold on a subgroup $H$ of finite index in the ordinary loop group. [The restriction theorem](../ZilberPink/PowerTraceRestriction.lean) needs neither normality of $H$ nor arithmetic stability of the associated covering. This applies to a complex tensor subquotient or a regular factorization after restriction. [The arithmetic corollaries](../ZilberPink/PowerTraceAdjoint.lean) include the rigid, reflection and rank-two sources.

For any fixed positive integer $m$, [the power criterion](../ZilberPink/PowerTraceVariation.lean) is an equivalence. Finiteness of the original dyadic character orbit is equivalent to finite-dimensionality of the span of translates of $g\mapsto\operatorname{tr}\rho(g^m)$ on the completion. In the [subgroup argument](../ZilberPink/PowerTraceAlgebra.lean), taking $m=[\pi_1:H]!$ puts every ordinary loop power in $H$. The conclusion does not impose a bound on this index.

To see why powers suffice, choose finitely many spanning power characters. At one group element let $q$ be the product of the characteristic polynomials of their $m$-th power matrices. All positive power traces of $q(A^m)$ vanish for every corresponding matrix $A$ in the family. [The nilpotence argument](../ZilberPink/PowerTraceNilpotent.lean) uses stabilization of the ideals generated by powers in the matrix polynomial algebra and detection of idempotents by their trace. For rank $r$ this gives [the common annihilator](../ZilberPink/PowerTraceTest.lean) $q(X^m)^r$. Consequently only finitely many traces occur at each element. [Words of length at most $2r^2$](../ZilberPink/PowerTraceDense.lean) in a finite monoid alphabet of ordinary loops determine the completed character by continuity. The abstract argument for the target needs characteristic zero and uses no semisimplicity hypothesis.

### The original and moving trace criteria are equivalent

On any smooth irreducible model choose a monodromy split $D$ for $V$ at $x$. For any family of continuous automorphisms of the completed loop group, [finite dyadic character orbit for the moving summand is equivalent to finite orbit for $V$](../ZilberPink/AdjointTraceCriterion.lean). Thus the original variation's Hodge return test on the punctured line and its small trace and embedding packet tests on the projected curve are necessary and sufficient for the existence of the specified arithmetic moving adjoint. The uniform eventual packet theorem can use the rank of the original variation. These equivalences also allow one arithmetic moving adjoint to serve as the source for the tensor subquotient transfer.

The moving representation records conjugation on the Lie algebra of algebraic monodromy. [The kernel on the complex algebraic group is finite](../ZilberPink/AdjointTraceKernel.lean) because its Lie algebra lies in the intersection of the monodromy Lie algebra with its centralizer. This intersection is zero. [Every infinitesimal bracket automorphism is inner and its exponential lifts](../ZilberPink/AdjointTraceExponential.lean). Conjugating by a lift preserves the trace upstairs. Consequently the finite set of compatible traces is locally constant as the bracket automorphism varies. [Finitely many connected pieces](../ZilberPink/AdjointTraceValues.lean) give finitely many traces over the entire conjugacy class under bracket automorphisms.

[Equal moving characters](../ZilberPink/AdjointTraceConjugator.lean) supply a bracket-preserving conjugator. [Integral polynomial equations](../ZilberPink/AdjointTraceTransport.lean) hold on both geometric representations after dyadic completion. An abstract field embedding into the complex numbers transfers these equations, giving [pointwise finiteness](../ZilberPink/AdjointTraceSubstitution.lean) for the original character. [Finitely many short ordinary words](../ZilberPink/AdjointTraceShort.lean) then give finiteness of its orbit. The field embedding is used only for algebraic identities. No continuity of that embedding is assumed.

This proves an equivalence of finiteness properties. It does not assert equality of orbit sizes, construct an arithmetic extension of the full original system, or supply the return estimates in general.

In a [faithful spread](../ZilberPink/AdjointTraceSpread.lean), finite orbit of the original character under total-group conjugation is likewise equivalent to each of the rational and completed extension conditions for the moving adjoint. [Both extensions exist](../ZilberPink/AdjointTraceTotal.lean) if the fiber monodromy of $V$ occurs, after finite-index restriction, as a complex tensor subquotient of the restriction of any finite-dimensional representation of the total loop group. This is a criterion for a specified spread and total representation.

### The direct image on the punctured line

Fix a smooth irreducible curve, its arithmetic finite projection to the punctured line and an algebraic mark. For any variation on the curve and any choice of the [direct-image charts](../ZilberPink/AAILine.lean), [finite trace orbit on the curve is equivalent to finite trace orbit on the line for the direct image](../ZilberPink/InducedTraceAdjoint.lean). In particular the curve's moving adjoint exists in the specified sense if and only if the punctured-line Hodge return test passes for the direct image of the original variation. The test for the direct image of its moving summand is equivalent as well.

For the forward direction [the translates of one marked sheet generate all the summands](../ZilberPink/InducedTraceSheet.lean). Take the factorial of the index of the completed curve group in the completed line group. For every line loop, each conjugate of that power of the loop lies in the image of the curve group. Over the finite-index Galois subgroup preserving that image, [polynomials for the resulting finitely many curve elements](../ZilberPink/InducedTraceValues.lean) combine to annihilate the substituted line matrices on all the summands. This gives [the required finiteness on the line](../ZilberPink/InducedTraceTransfer.lean). The reverse direction uses [restriction to the marked summand](../ZilberPink/ArithmeticLineTransfer.lean). The proof compares the concrete pointed actions for the chosen projection and makes no claim about independence from an arbitrary change of projection.

### Returns to individual covering sheets

[CoordinateCover](../ZilberPink/SheetReturnsLift.lean) describes a surjective topological covering given by coordinate projection, with fibers of size at most `b`. Over an open ball in the independent coordinates, every point of the initial fiber determines a continuous lifted sheet. [SheetReturnsAtlas](../ZilberPink/SheetReturnsAtlas.lean) identifies the labels with every fiber over the ball. [Presented](../ZilberPink/SheetReturnsField.lean) requires the total space to be an open piece of the zero set of the equations over the field, contained in one complex prime locus and including all points generic over that field. These conditions give open tests that distinguish the sheets. They hold, for example, on a principal open set of a geometrically irreducible locus defined over the field if the cutting polynomial does not vanish identically there.

For a chart lying entirely under the covering, [FineSheet.of_covering](../ZilberPink/SheetReturnsBranch.lean) supplies the fields of the cover used in the return argument. [CoarseBox.returns_of_covering](../ZilberPink/SheetReturnsCoarse.lean) gives an algebraic point on any specified sheet and a simultaneous lower bound on conjugate mass in every sheet. Its height bound applies to the base coordinates. [disk_returns_on_covering](../ZilberPink/SheetReturnsFine.lean) gives the strict saving at fine depth under `Adelic.RationalSpecialization`, with the field extension degree constrained as stated. The covering, arithmetic presentation, and inclusion of the full moving chart in the base of the covering are hypotheses. The result does not produce a Hodge sector or its arithmetic presentation.

### Choosing a representative of an arbitrary moving prime

[exists_recentered_coarseBox](../ZilberPink/GenericGridReturn.lean) starts with a maximal system at any sequence of tuples and a scale tending to infinity along the ultrafilter. It constructs a second center with the same complex prime eventually. At the second center the coordinates are moderate at exponent zero and negligible low tests vanish. Consequently the coarse charts and their subpower return estimates apply, even if the original tuple has no size bound or gap. The second center can be far from the first.

[exists_separatedAt_in](../ZilberPink/GenericGridReturn.lean) allows a prescribed subset of each prime if its projection to a full set of coordinates covers a ball with moderate center and moderate inverse radius. The separation exponent is then the exponent for those bounds. This version lets a caller preserve a branch in which there is such a ball.

The proof avoids a summable family of [root disks](../ZilberPink/GenericGridDisks.lean) in intervals whose lengths scale with the prescribed radius. Iterating over the coordinates gives [bounds at all arithmetic budgets](../ZilberPink/GenericGridForms.lean) simultaneously. [Low equations for projected graphs](../ZilberPink/GenericGridFiber.lean) transfer separation to every point of the chosen fiber, including nonvanishing of each low test outside the prime. [SeparatedAt.prime](../ZilberPink/GenericGridPrime.lean) proves eventual equality of the two complex primes via their local defining equations. No arithmetic specialization assumption enters this choice. A geometric restriction or a transport path inside a prescribed sector still requires separate control.

### Real sampling in a specified connected component

[exists_component_sample](../ZilberPink/RealSamplingPiece.lean) applies to tuples of real numbers represented in complex affine space. It allows polynomial equations, nonnegative real parts of polynomial values, and strictly positive real parts. The polynomials can be applied after a map with low polynomial coordinates. Each list is finite at each index and must satisfy `LowHeightList`. Its length can vary. [exists_complex_sample](../ZilberPink/RealSamplingComplex.lean) allows the tests to involve a complex tuple and its conjugate. Given a sequence satisfying the conditions eventually, both results return algebraic samples eventually in the connected components of the original tuples. The common field degree and all absolute logarithmic coordinate heights are bounded by one subpower sequence. No size bound on the original tuples or quantitative openness assumption is needed.

This supplies the component sampling used for coarse returns in the arithmetic comparison argument by an extremum proof. At a real tuple the local [implicit sheet respects conjugation](../ZilberPink/RealSamplingSheet.lean). A coordinate with a real local maximum has zero complex differential on the [tangent space](../ZilberPink/RealSamplingTangent.lean). Exact tangent projection then forces that coordinate to be [constant on the complex prime](../ZilberPink/RealSamplingCritical.lean) eventually. Successive coordinate maxima force the prime to be a singleton, giving [subpower arithmetic cost](../ZilberPink/RealSamplingCost.lean). An extra [positive slack variable](../ZilberPink/RealSamplingSlack.lean) bounds the size of the tuple and keeps strict inequalities away from zero. Its positive levels are compact on the chosen component. [Persistence of zeros](../ZilberPink/RealSamplingZero.lean) and [connectedness of real sheet neighborhoods](../ZilberPink/RealSamplingComponent.lean) allow the maximization argument on that component.

The result concerns a fixed ambient dimension, eventually along the given ultrafilter. It gives no explicit numerical exponent for the sample cost at a single scale. Membership of an arbitrary semialgebraic connected component is stated using the ordinary Euclidean topology. The theorem by itself does not construct a transport path in a singular set.

### Reachable coarse charts and depth

[exists_reachable_box](../ZilberPink/ReachableBox.lean) starts at any tuple sequence with a maximal system and a prescribed list of strict inequalities on the tuple and its conjugate. The list is finite at each index, satisfies `LowHeightList`, and holds eventually at the tuple. The scale tends to infinity. The theorem finds an exponent-zero gap representative of the same moving prime and a whole coarse sheet near that representative. Every point of the sheet is joined to the original tuple by a path inside its prime. Along that path the specified inequalities hold, the selected equations vanish and the completed Jacobian stays invertible.

At each sheet point the inequalities and Jacobian condition still hold everywhere on an ambient closed ball of radius exp(−r), with r subpower. Consequently [coord_lower_of_reached](../ZilberPink/ReachableBox.lean) bounds the negative log modulus of every coordinate whose zero hyperplane misses the prescribed open set. This bounds the depth throughout the sheet when punctured boundary coordinates occur among the entries of the tuple.

The proof first [reaches an algebraic sample](../ZilberPink/ReachableSample.lean) in the same regular component. [Strict inequalities](../ZilberPink/ReachablePositive.lean) and [control of the normalized Jacobian](../ZilberPink/ReachableCenter.lean) persist under negligible perturbations. This yields an actual [ball with subpower log inverse radius](../ZilberPink/ReachableBall.lean), a [well-conditioned projection](../ZilberPink/ReachableMotion.lean), and a [separated point](../ZilberPink/ReachableGap.lean) on its local inverse.

[reachable_cover_returns](../ZilberPink/ReachableReturns.lean) combines this construction with unconditional Hilbert specialization. For a presented coordinate covering over the regular region it gives a single algebraic point on a specified sheet with projected heights at most D(5D+14) and inverse mass at most [E:ℚ] bD on every sheet. D is subpower and independent of the covering. All points counted in the packets satisfy the path and depth estimates. This is the coarse comparison of §14.2 in an affine coordinate presentation. It does not need adelic specialization. It requires the indicated open region and covering. It supplies neither an algebraic compactification with Hodge sectors nor a comparison of Betti and arithmetic transports along the paths.

### Field of definition of the moving complex prime

[exists_defining_field](../ZilberPink/MovingPrimeField.lean) supplies a number field of subpower absolute degree for every maximal system, eventually along the ultrafilter. It contains i and the coefficients of all completed equations. Over that field and every larger embedded field, the zero set of the contracted prime is exactly the original complex prime locus.

A regular algebraic sample in the same component supplies the extra field elements needed to distinguish that component. Automorphisms fixing the enlarged field [preserve the component](../ZilberPink/MovingPrimeFieldChart.lean) by uniqueness of the prime at the regular point. [Number-field separation](../ZilberPink/MovingPrimeFieldDescent.lean) reduces descent of equations to rational descent by recording the elements of the field as additional coordinates and distinguishing its finitely many other embeddings. This result bounds the field degree. It does not estimate degrees or heights of a generating set of the entire prime ideal.

### Covers integral over the coefficient field

[OverField](../ZilberPink/OrbitPacketsCover.lean) describes a coordinate covering with total space open in the common complex zeros of a prime ideal over its coefficient field, containing every point generic over that field. The ideal is written as a contraction from complex coefficients. [Faithful flatness](../ZilberPink/OrbitPacketsPrime.lean) shows that every prime over the coefficient field can be written this way. In particular any principal open of that arithmetic prime has the required presentation. Geometric irreducibility of the total space is unnecessary. The covering, its fiber bound and the inclusion of the lifted base disk in its base are inputs.

[Generic fibers](../ZilberPink/OrbitPacketsGeneric.lean) can be moved into an arbitrary projected open set by translating an algebraically independent tuple over the coefficient field containing the Gaussian rationals. Counting embeddings gives a degree bound that includes all complex components together. [Coarse returns](../ZilberPink/OrbitPacketsCoarse.lean) then give a common algebraic point on a designated lift with a packet on every lift. The bound on the inverse mass is the product of the degree of the constants, the covering bound and the coarse-box budget. The height bound controls the projected lift. There is no unconditional subpower bound on the degree of the returned point.

[Fine returns](../ZilberPink/OrbitPacketsFine.lean) give a uniform saving at every depth `k` between two fixed powers of the scale above the moderation exponent. One may take the covering over a disk as small as the desired `exp(-k log k)` disk or over the larger available chart. The base must lie in the moving complex prime. Apart from the Gaussian rationals there is no required lower field for the coefficients of the covering. The degree of the coefficient field is bounded by a small power of the scale, and the covering degree is charged explicitly. This theorem assumes simultaneous height sampling on the arithmetic coordinate ring. The proposed general [adelic specialization input](../ZilberPink/DiskAdelicSpecialization.lean) suffices and remains unproved.

### Unconditional strict returns with at most one independent coordinate

[The small-dimension theorem](../ZilberPink/OrbitLineSmall.lean) proves the fine packet inequality on every sheet of the same coordinate covering, at a fixed power of the scale, without adelic specialization. The maximal low system must have dimension at most one. This dimension is that of the low locus of the **whole tuple**, which can include frame coordinates. A one-dimensional source alone does not ensure it.

[Going down](../ZilberPink/OrbitLineDensity.lean) supplies a complex prime with the given contraction through every complex point of the arithmetic equations. Generic points over the constants are thus dense in the full zero set. A [finite covering](../ZilberPink/OrbitLineClosed.lean) cannot lose a limit of lifts over a point still in its base. Together these facts show that [the fiber over each base point](../ZilberPink/OrbitLineFibers.lean) contains **every** solution of the contracted equations above it. This is valid in any dimension and bounds the conjugacy orbit of a lift over its base point by the covering bound.

In [dimension one](../ZilberPink/OrbitLineReturns.lean), one generic projected fiber gives the witness for the scalar cyclotomic packet argument. The preceding fiber bound controls the designated lift, and [one point](../ZilberPink/OrbitLineMass.lean) works for all sheet selections. Arbitrary finite parameter exclusions are allowed. In [dimension zero](../ZilberPink/OrbitLineConstants.lean), the coarse mass bound and the subpower height of the base lift already give the strict saving.

### Components of arithmetic covers and continuation of lifts

An [arithmetic piece](../ZilberPink/OrbitComponentEquations.lean) is a locally closed affine set given over an embedded coefficient field. At each point, take the ideal over that field of polynomials vanishing near the point on the piece. If the piece is smooth, this is a prime ideal. Over a number field, [density of generic points](../ZilberPink/OrbitLineDensity.lean) and finite generation show that the points with a given local ideal form an [open and closed subset](../ZilberPink/OrbitComponentClopen.lean). It may contain several path components.

Suppose a surjective finite coordinate covering has an arithmetic piece as total space and a connected base with local regular complex charts. [Holomorphicity of the local sections](../ZilberPink/OrbitComponentAnalytic.lean) gives regular charts on the total space. The [component through any chosen lift](../ZilberPink/OrbitComponentRegular.lean) is itself a surjective covering with the same upper bound on the fiber sizes. It has the arithmetic prime presentation needed for packets over the original number field. This applies to [pullbacks](../ZilberPink/OrbitComponentPullEquations.lean) along rational coordinate maps with denominators nonvanishing on the base. Neither connectedness of the pullback nor a bound on the coefficients of its equations is required.

[Reachable coarse returns](../ZilberPink/OrbitComponentReachable.lean) start with a maximal low system and strict real polynomial inequalities of low height at the original tuple. They give a new separated center, a sheet that stays inside the prescribed region and a field of subpower degree defining the regular open. These choices precede the choice of the covering. For any arithmetic covering over that open, choose a lift of the original point. At least one sheet over the new center can be reached from this lift by a path staying over the region. Any such sheet can be designated. [One algebraic point](../ZilberPink/OrbitComponentJoined.lean) then gives the mass bound on all such sheets. The inverse mass is bounded by the covering bound times the degree of the coefficient field times a subpower budget. The projected coordinates have subpower height. The degree of the returned point is unrestricted.

Every low nonvanishing test at a moderate center satisfying the gap condition [persists on its fine sheet](../ZilberPink/OrbitComponentContainment.lean). [Fine packet estimates](../ZilberPink/OrbitComponentFine.lean) hold on all sheets with the same arithmetic local ideal as the designated lift. They require height sampling only on that component. At fixed power depth the assumption can be removed when the maximal low system has dimension at most one. These results apply to supplied finite coverings and do not construct the arithmetic Hodge comparisons or their level covers.

### Constructing finite monodromy levels and returning to their sheets

Fix an [arithmetic curve projection](../ZilberPink/AALCurveProjection.lean) and an algebraic point on its source. For every continuous representation of the completed fundamental group at that point in a discrete finite group, write `b` for the order of its image. There is a [pointed kernel cover](../ZilberPink/LevelReturnDescent.lean) of degree `b` defined over a field of degree at most `C b^t`. Both constants depend only on the pointed projection. The subgroup fixing this field fixes the entire finite representation. Indeed, a [finite alphabet](../ZilberPink/LevelReturnIndex.lean) of ordinary loops determines each Galois translate by continuity and density. Counting its possible values bounds the stabilizer index. The [pointed tower theorem](../ZilberPink/ArithmeticTowerAction.lean) then descends the marked cover and the graph of its projection. No finite orbit assumption on the characteristic-zero trace is needed here. This finite-level result allows the field degree to grow with the level.

[Joint affine coordinates](../ZilberPink/LevelReturnCover.lean) present the descended tower as a coordinate covering. [Reduction of the actual integral loop matrices](../ZilberPink/LevelReturnMatrices.lean) modulo `2^l` has image order at most `2^(l r²)` in rank `r`. A [single nonvanishing polynomial](../ZilberPink/LevelReturnProjection.lean) ensures that the smooth open of the moving low system projects to the specified arithmetic base. This step uses the fact that the base is fixed before the sequence of levels is chosen.

[Coarse returns](../ZilberPink/LevelReturnCurve.lean) now construct the actual kernel cover and its packets in any dimension of the moving low locus. The coefficient field of the packets has degree at most `C b^t` times a subpower budget. There is no degree bound for the selected algebraic point in this statement. The inverse mass costs another factor of `b` times a subpower budget. One point works for every sheet reached from a prescribed lift while staying over the indicated region. The region includes the auxiliary nonvanishing condition.

For a moderate tuple with the gap property, [fine returns](../ZilberPink/LevelReturnSaving.lean) absorb the covering degree and the cost of its constants into a strict saving, uniformly for all finite representations whose image order is at most a sufficiently small power of the scale. They hold on the arithmetic component of the designated sheet. This uses either dimension at most one of the whole low locus or the unproved adelic specialization statement. [Isolated fibers of the projection at the centers](../ZilberPink/LevelReturnDimension.lean) suffice for the dimension bound, including when extra coordinates are locally determined by equations of low height. In this case the [dyadic-level result](../ZilberPink/LevelReturnDyadic.lean) is unconditional for all variations and all levels with `l r² log 2 ≤ η log u` at a fixed positive exponent `η`.

For the curve coordinates alone, the low locus has dimension zero precisely when both the degree and height of the centers admit a [common subpower bound](../ZilberPink/LevelReturnPoints.lean). Otherwise [every sheet of the full kernel cover](../ZilberPink/LevelReturnAll.lean) receives the strict packet bound at the same algebraic point. A local equation on a lift of the nonconstant branch propagates by analytic continuation over the connected kernel cover. This proves that all its sheets have the same arithmetic local ideal, and the duplicated base coordinates can then be discarded. Arbitrary extra frame coordinates need not yield isolated fibers.

The [full image group acts on the right](../ZilberPink/LevelReturnDeck.lean), freely and transitively on each fiber. [Every deck graph](../ZilberPink/LevelReturnEquivariance.lean) descends over the field already charged for the kernel level. Thus the data field of a single lift contains all the others, and substitutions fixing the level field [commute with the right action](../ZilberPink/LevelReturnTransport.lean). In [`curve_translations`](../ZilberPink/LevelReturnAllTranslations.lean), choose a sheet as origin. For every prescribed image element `w`, the strict mass bound now holds for embeddings which carry **every** label `g` to `w*g` over one common nearby parameter. The same data tuple works for all `w`, and all number field enlargements are permitted. These results supply packets for finite geometric monodromy levels on the specified curve. They do not produce a characteristic-zero arithmetic extension of monodromy or a comparison of measured Hodge jets.

### Uniform depth on one arithmetic curve

There is an [individual-depth return theorem](../ZilberPink/RegionDepthUniform.lean) for any fixed pointed arithmetic curve projection. Fix $\tau>0$. There are $\epsilon>0$ and $k_0$ such that the following holds for every integer $k\ge k_0$. In the affine curve coordinates, take any finite collection of strict inequalities of the form $\operatorname{Re} P(z,\bar z)>0$. Each polynomial's coefficient field degree, total degree and normalized base-two coefficient heights are at most an integer $b\le k^\epsilon$. The coefficient fields may differ. Specify any point in the region.

The theorem constructs an [analytic disk](../ZilberPink/RegionDepthDisk.lean) of parameter radius $\exp(-k\log k)$ in the same path component of the region on the curve. The parameter is one coordinate of the point, the parametrization is $2$-Lipschitz, and a closed ambient ball of radius $\exp(-k^\tau)$ around each of its points still satisfies the inequalities. For **every** continuous finite representation of the pointed completed curve group with image order at most $k^\epsilon$, the disk admits [simultaneous return packets](../ZilberPink/RegionDepthPacket.lean) for **all** translations of a whole kernel fiber. One may prescribe a sheet as origin and exclude the zero set of any nonzero integral polynomial in the parameter. On the returned algebraic base tuple with common height bound $h$, every packet has positive absolute mass $\mu$ and

$$h+k^\epsilon\le k^{1-\epsilon}\mu.$$

The coefficient field degree is at most $k^{1/\epsilon}$. There is no corresponding upper bound on the degree of the common data point. The constants are existential and are independent of the number of inequalities and the representation. The disk center may differ from the specified point. The [recentring lemma](../ZilberPink/BandRegionCenters.lean) allows either arithmetic or transcendental initial points. In the [ultrafilter statement](../ZilberPink/BandRegionPackets.lean), if the initial sequence lacks a common subpower height and degree bound, the disk is also contained in the initial complex low locus. No assumption of adelic specialization, a gap or moderation at the initial points is needed for the individual-depth theorem.

### Reading the moving rows of geometric monodromy

[`StableOverAlgebraics.exists_uniform_bandDisks`](../ZilberPink/RegionDepthAmbient.lean) chooses a single pointed arithmetic curve surjecting on the ordinary fundamental group of a smooth irreducible arithmetic model. On this curve the return theorem works for all variations on the ambient base. The level reads the **enlarged** dyadic lattice of degree-$d$ polynomial functions on the closure of those geometric monodromy matrices lying in the generic group. One may use any separating family of translated rows. For rank $r$ the theorem allows $m$ digits whenever

$$
(m+1)\big((d+1)^{2r^2}+2r^2\big)3^{r^2}\log 2\le\epsilon\log k.
$$

Indeed the [ordinary generic loop subgroup](../ZilberPink/ShortBandLoops.lean) has index $i\le 3^{r^2}$. On it, the kernel of the action on the full $m$-digit band has index at most $2^{mq^2}$ with [lattice rank](../ZilberPink/ShortBandDegree.lean) $q\le(d+1)^{r^2}$. Its [normal core](../ZilberPink/ShortBandCore.lean) in the full group has index at most $(i2^{mq^2})^i$. This produces a [finite completed level](../ZilberPink/ShortBandLevel.lean) without a denominator bound for the enlarged lattice. For any desired dyadic motion, the [path comparison](../ZilberPink/RegionDepthRestriction.lean) selects a label. Paths reaching the corresponding pair of lifts exist. For **any** such pair of paths to the same parameter, following the second and reversing the first gives an ambient loop with the prescribed marking. On any shorter band and any number of copies, identity evaluation after that loop is the desired row.

This verifies a geometric finite-level part of [EZP §16 on transport over short bands](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L12188-L12221). The regions and returned points are on the single curve. The theorem gives no estimate in a prescribed ambient region that misses that curve, and does not identify its finite permutation transport with an arithmetic transport of the full Hodge filtration.

### Cutting a low locus inside the prescribed region

[`MaximalSystem.cut_returns`](../ZilberPink/CutReturnPackets.lean) applies in arbitrary ambient and intrinsic dimension. It starts with a tuple sequence on the selected prime whose specified coordinates lie in a fixed locally closed piece over a number field. The prescribed region consists of strict low-height polynomial inequalities in the tuple and its complex conjugate. Only the common scale must tend to infinity. The original centers need no size, gap or independence assumption.

After recentering, the dimension is the minimum of the original dimension and one. The new prime lies over the old ideal. The sheet, the paths to the original tuples and the projected paths stay in the prescribed region and base. The inequalities and invertibility of the completed Jacobian hold on ambient balls of radius $\exp(-r_a)$ for a subpower sequence $r$. At each fixed positive power depth, one saving and one degree budget work simultaneously for all supplied arithmetic coordinate covers within that budget. The proof gives the full `LevelPackets` conclusion on each component of the pullback to the regular open of the cut. In particular it does not require `Adelic.RationalSpecialization`. **A cut can disconnect a covering.** Paths on the original higher-dimensional base need not be realizable on the cut. The theorem does not claim a fine return for every original sheet or full-dimensional independent coordinates.

The [cut](../ZilberPink/CutReturnSystem.lean) starts at a low algebraic point reachable from the given tuple. All but one of its completed Jacobian coordinate values are held fixed. A small local perturbation makes the free value transcendental, ruling out a zero-dimensional prime. [Differentiation](../ZilberPink/CutReturnDimension.lean) bounds the dimension from above. A [second sampling step](../ZilberPink/CutReturnReached.lean) gives moderate coordinates and gap at threshold zero while retaining the original strict tests.

[`cut_returns_nearby`](../ZilberPink/CutReturnNearby.lean) confines the full region and the paths to distance $2^{-b_a}$ from the initial tuple when its coordinates are moderate at threshold zero and $b$ is subpower. The [fixed-curve version](../ZilberPink/RegionNearUniform.lean) gives deterministic full-fiber return disks within $2^{-b}$ of any center of norm at most $2^b$, with test budget $b\le k^{\epsilon/2}$ at depth $k$. The confinement uses four Gaussian-rational linear inequalities per complex coordinate.

### Moving the curve to a prescribed region of the base

[ParallelAmbient](../ZilberPink/ParallelAmbient.lean) gives a uniform estimate in
every nonempty affine chart of a smooth irreducible model stable over the
algebraic numbers, provided the model has more than one point.
`StableOverAlgebraics.exists_chart_bandDisks` fixes an arithmetic projection
and a family of parallel line restrictions once per chart. For each
$\tau>0$ there are $\varepsilon>0$ and $k_0\ge1$. At any depth $k\ge k_0$,
take any finite list of strict positivity tests in the chart coordinates and
their conjugates from `Precision.tests` of budget at most $k^\varepsilon$.
Start at any point of the chart satisfying the tests, including points
outside the projection open.

[ChartDisk](../ZilberPink/ParallelChart.lean) selects an arithmetic curve whose
fundamental group maps onto that of the base. Its algebraic mark has degree
and logarithmic coordinate height bounded by $k^\tau$. The indicated field
containing the mark and the fixed family constants also has degree at most
$k^\tau$. Paths from the starting point to the mark and to the points of
the resulting disks stay in the test region. The one-dimensional parameter
disk has radius $\exp(-k\log k)$ and a holomorphic, $2$-Lipschitz lift.
Closed balls of radius $\exp(-k^\tau)$ around lifted values satisfy the tests
pulled back by dropping the first coordinate. `ChartBudget.nearby` confines
the region to distance $2^{-b}$ from the starting chart coordinates if their
norm is at most $2^b$, the tests have budget $b$, and
$[\mathbf Q(i):\mathbf Q]+3(b+3)+1\le k^\varepsilon$.

The disk can be selected before specifying the finite group representation.
For any continuous homomorphism from the completed curve group to a finite
discrete group with image of order at most $k^\varepsilon$, the field for
the pointed kernel cover has degree at most $k^{1/\varepsilon}$. For each
initial label and each nonzero integer parameter polynomial to avoid,
[PacketBound](../ZilberPink/RegionDepthPacket.lean) chooses one algebraic fiber
for all translations of its labels. In every finite extension of the point
field, each translation occurs on a set of embeddings of absolute fraction
$\mu$ with $h+k^\varepsilon\le k^{1-\varepsilon}\mu$, where $h$ bounds the
logarithmic coordinate heights on the base of the cover. There is no bound
here on the degree of this final point. The earlier degree bound applies to
the mark. [ChangedBandDisk](../ZilberPink/ParallelChanged.lean) reads the
dyadic rows for a variation on the original base in any prescribed marking,
using any path to that marking from the curve mark. As in the fixed-curve
result, the number of digits allowed by the estimate is logarithmic in $k$.

The [uniform field bound](../ZilberPink/ParallelLevel.lean) is
$[J:\mathbf Q] D! b^t$ for initial field $J$ containing the family constants
and mark, vertical polynomial degree $D$, and image order $b$.
[Motion of the punctures](../ZilberPink/ParallelTransport.lean) and
[Schreier generators](../ZilberPink/ParallelAlphabet.lean) give a single $t$
for every good offset. [Selection](../ZilberPink/ParallelSelection.lean)
moves to an algebraic mark within the open region. A second choice along
the slice gives a [one-dimensional system](../ZilberPink/ParallelCenters.lean)
to which the [simultaneous return estimate](../ZilberPink/ParallelRegion.lean)
applies. [Uniformity](../ZilberPink/ParallelUniform.lean) follows by contradiction
over a sequence of depths.

These paths can leave a prescribed proper algebraic subvariety of the base.
The estimate for open regions does not place the disks in a separately
specified locus of polynomial equalities. It also supplies no comparison of
the Hodge filtrations at conjugate points.

### Return disks inside a prescribed curve

[PrescribedCurve](../ZilberPink/PrescribedCurve.lean) starts with a connected
arithmetic curve over a punctured line. Its presentation includes a finite
list of equations and a polynomial whose nonvanishing removes the punctures
on their common zero set. The coordinates consist of the line parameter
and the affine chart coordinates of the curve. The field $J$ contains the
coefficients of the list and the polynomial. No mark is required as input.

[PrescribedCurve.uniform_disk](../ZilberPink/PrescribedUniform.lean) fixes the
coordinate count $n+1$, a bound $m$ for the projection degree and number
of punctures, and a positive exponent $\tau$. It gives $\varepsilon>0$
and a starting depth $k_0$ independent of the curve. At any $k\ge k_0$,
take an integral budget $b\le k^\varepsilon$. Require $[J:\mathbf Q]\le b$
and membership in the degree and height tests of budget $b$ for each
defining equation, the pole polynomial and each strict test defining the
region. From any point satisfying those tests on the prescribed curve,
one can reach a mark of degree and logarithmic coordinate height at most
$k^\tau$ **on that curve**. The return disk for all continuous finite
representations of its completed loop group obeys the same radius, field
and packet bounds as in the open-region estimate.

[Uniformity in the kernel](../ZilberPink/PrescribedKernel.lean) only requires
one field containing the equations and mark. The punctures form an invariant
set over that field and adjoining all of them costs at most $m!$ in degree.
[Motion of configurations](../ZilberPink/PrescribedPunctures.lean) identifies
the punctured planes with the same number of punctures. Schreier's bound
therefore gives one generator budget for all the curves. The
[implicit prime](../ZilberPink/PrescribedPrime.lean) retains every equation
as the list varies, and finite fibers bound its dimension by one.

[PrescribedCurve.uniform_imageDisk](../ZilberPink/PrescribedChart.lean) also
allows starting at a point of the Zariski image closure of a regular map
into another base. In the specified target chart its coordinates must be
among the tuple coordinates of the curve. The target can vary. The paths
and projected disk stay in the closed image and the strict test region,
even if the starting point is omitted by the map. The statement reports
the disk and its radius in the supplied curve coordinates.

[HasDisk.reads](../ZilberPink/PrescribedBand.lean) accepts any homomorphism
from the curve loop group to the loop group of a smooth base, including
the map of the indicated curve followed by a change of reference point.
[Mark.visible_iff](../ZilberPink/PrescribedVisibility.lean) characterizes
exactly the ambient markings read by geometric path differences on the
restricted kernel cover. The image of the loop homomorphism must contain
a generic-group loop with that marking to the specified number of digits.
Surjectivity on the chosen finite labels suffices for every marking.
For instance, a curve holding one factor of a product constant cannot
detect nontrivial monodromy in that factor by geometric loops.

[uniform_sliceDisk](../ZilberPink/PrescribedSlice.lean) applies to *any*
prescribed good offset of the parallel family of an arithmetic projection
if the offset has degree and logarithmic height at most $b$. In this case
the ambient loop map is surjective. The whole band is available, and
the path to the mark stays on the prescribed slice. No general bound
on the presentation, projection degree or number of punctures of an
arbitrary curve cut out of a moving locus is proved here.

### Choosing a slice inside a prescribed closed set

[The closed-set theorem](../ZilberPink/SliceWitnessModel.lean) applies to a fixed
arithmetic projection and parallel direction on a smooth irreducible stable
base. It allows the closed set $Y$, the local defining equations, the strict
region tests and the initial slice to vary. Starting from the prescribed
point, one must be able to reach a witness on an admissible slice within $Y$
and the tested region. Near the witness every simultaneous zero of the local
equations must belong to $Y$. On the slice their zeros must accumulate at
the witness through distinct points. For every $\tau>0$ there is a uniform
$\varepsilon>0$ and threshold such that test cost at most $k^\varepsilon$
suffices. The new mark and its coefficient field have cost and degree at
most $k^\tau$. Its whole slice maps into $Y$, and the disk gives the same
ambient finite-band reads and strict packet estimates as in the unrestricted
chart. There is no bound on the initial offset or on global equations for
$Y$. The output need not be on the same slice. If the local equations
[isolate a single slice](../ZilberPink/SliceWitnessFixed.lean), they bound
the cost of its offset. In this case the result applies to every strict
test region on that very slice, even far from the isolating germ.

[The argument](../ZilberPink/SliceWitnessSample.lean) records a point and its
offset together. Moving slightly on the initial curve makes every bounded
test that vanishes there vanish on a neighborhood in the curve. A nonzero
vertical tangent then gives a strict [dimension drop](../ZilberPink/SliceWitnessRank.lean)
under projection of the implicit arithmetic system to the offset system.
At every joint sample regular for both systems, the fiber has other points
arbitrarily close by the isolated-fiber dimension theorem. The low equations
carry over to the prime locus. [Any polynomial consequence on the selected
germ](../ZilberPink/SliceWitnessBranch.lean) also carries over, regardless of
its coefficients. A [finite family of algebraic tests](../ZilberPink/SliceWitnessOffsets.lean)
keeps the new algebraic offset admissible. Analytic continuation on the
connected covering curve extends the equations from the accumulating
fiber to the whole new slice.

The accumulation condition matters. A varying proper subvariety need not
contain any such branch. The result does not furnish all ambient
monodromy values inside arbitrary proper subvarieties.

## One word at a time

Fix a rank $r$ and a finite monoid generating alphabet $S$ of the ordinary loop group. Write $W_d$ for the elements represented by words of length at most $d$ in $S$. For the action of the parameter fundamental group on a punctured plane, let $t_b(w)$ be the original integral trace at the image of $w$ under the braid $b$. For the Galois action at an algebraic parameter, use the continuous dyadic trace at the image of the completed word. Let $N_m(w)$ count the distinct residues of $t_b(w)$ modulo $2^m$ as $b$ ranges through **the entire acting group**.

Here are two independent [scalar tests](../ZilberPink/ScalarOrbitReadings.lean). Either one is necessary and sufficient for a finite trace orbit.

* For each $w\in W_{2r^2}$ there are arbitrarily large $m$ such that every $b$ fixing all readings on $W_{2r^2}$ modulo $2^m$ fixes the reading at $w$ modulo $2^{m+1}$.
* For each $w\in W_{2r^2}$ and every positive integer $A$ there is an $m$ with $A N_m(w)<2^m$.

The precisions for different words need not coincide. If the orbit is finite its size is at most $(4^{|W_{4r^2}|})!$. If it is infinite, one word in $W_{2r^2}$ has $N_m(w)\ge 2^{m-n}$ for every $m\ge n$, with $n$ depending on the system. Indeed, at precision $n+k$, the first $2^k$ powers of one substitution attain all residues lifting the original reading at precision $n$.

The [family theorem](../ZilberPink/ScalarOrbitFamily.lean) applies at any parameter, without a separation or arithmetic genericity condition. Its first test is also equivalent to existence of the moving integral extension over a subgroup of finite index in the total space. On [a faithful spread](../ZilberPink/ScalarOrbitSpread.lean) these tests characterize inclusion of the Betti representation in a pullback from a stable model. For [arithmetic punctured planes and projected curves](../ZilberPink/ScalarOrbitArithmetic.lean), using the original trace, they characterize existence of the moving dyadic adjoint extension. The displayed bound estimates the size of the original trace orbit. It does not bound every index in the construction of those extensions.

Here is the reason one fixed word suffices. For every pair of integral dyadic traces of rank $r$, divide their difference by any common power of two, then reduce modulo four. [Four traces at a time](../ZilberPink/ScalarOrbitWords.lean) and [the local-ring short word lemma](../ZilberPink/WeilResidueAlgebra.lean) show that $W_{4r^2}$ determines every such function even when comparing different divisors. Substitution [permutes a finite set of these functions](../ZilberPink/ScalarOrbitDifferences.lean). If an element of the kernel moves a trace, a first unequal digit occurs at some short word. [Squaring](../ZilberPink/ScalarOrbitIncrement.lean) moves that digit up one place at the *same* word. [Induction on the digits](../ZilberPink/ScalarOrbitBall.lean) fills a whole residue class. Consequently the kernel fixes every finite orbit point. The proof works without semisimplicity. It is a scalar version of the displacement argument in [§2.1](../../main.tex).

This implication does not supply the scalar hypotheses in general. Lifts tested only on an approximating curve concern its subgroup of the parameter group. The argument does not replace these subgroups by the full braid group, or identify arithmetic and Betti period transports.
