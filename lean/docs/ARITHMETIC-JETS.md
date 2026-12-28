# Arithmetic bounds and trace readings on a punctured line

[Appendix A of the manuscript](../../main.tex) needs operators whose cost grows at most linearly with the truncation length. **For fixed rank, step count and number of ordinary centers and punctures, Lean bounds the slope linearly in the dyadic level and the coordinate heights, independently of the number of copies.** It also constructs finite operators that read a monodromy trace. The open comparison in Lemma 2.2 controls the number of digits remaining after the first discrepancy between two packets of readings.

The frame, transport operator, doubled determinant-one matrix and trace experiment follow [OpenAI, *Adelic comparison for tensors and Hodge filtrations* (ADC), §§H4 and H7](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14719). For the finite-place issue compare [Lemma H.13 and its application](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15517). The proof here bounds Taylor coefficients directly. ADC treats the inertia model on a punctured open rigid disk. The Lean result concerns the Gauss bound at an ordinary center. It does not identify a torsor on a rigid disk or treat ramified centers.

## The bound

Let $p,t$ be finite sets in a number field $K\subset\mathbb C$ representing the punctures and the allowed ordinary centers. Write $h$ for the absolute logarithmic Weil height. For a representation of the based loop group in $\mathrm{GL}_r(\mathbb Z/2^M\mathbb Z)$ with $M\ge1$, set

$$
S=t\cup\{(a-b)^{-1}:a\in p,\ b\in t\},\qquad
H_0=\log 8+\sum_{x\in S}h(x),\qquad
Q=|\mathrm{GL}_r(\mathbb F_2)|^3\,4^{r^2(M-1)}.
$$

[`exists_bounded_frame`](../ZilberPink/ArithmeticJets/Transport.lean) realizes the image as the deck group of a connected arithmetic cover and chooses a normalized frame. It gives one extension $L/K$ and offsets **before** choosing a permutation register, two lists of at most $k$ steps each, and truncation lengths $d,\ell$. The steps must have their centers among the allowed ones. The doubled matrix $V$ over $L$ has determinant one. For some $C\ge0$,

$$
\operatorname{operatorHeight}(V)\le
\log 8+k C+12 k(d+\ell)(H_0+\log Q).
$$

At each infinite place take the larger of the absolute log Euclidean operator norms of $V$ and $V^{-1}$, with weight two at a complex place. At each finite place take the log of the largest of one and the absolute values of the entries of both matrices. The finite absolute values include the local weights of the product formula. Divide the sum by $[L:\mathbb Q]$. The theorem also gives separate bounds at every finite place and every complex embedding.

The coordinate term stays unchanged under a field extension. If $h(x)\le H$ on $p\cup t$, then

$$
H_0\le\log 8+|t|H+|p||t|(\log 2+2H),\qquad
\log Q\le r^2(2M+1)\log 2.
$$

Thus the slope is uniform in register size. It is linear in $M$ and $H$ when $r,k,|p|,|t|$ are bounded. **The field degree, offsets and approximation constant can depend on the cover, the level and the chosen parameters.** Taking a limit in the truncation length first matters.

## Why the finite-place slope is controlled

1. [Regular functions](../ZilberPink/ArithmeticJets/Regular.lean) stay regular under Hasse differentiation in the base coordinate. Invariants descend to rational functions with possible finite poles only at punctures. If all punctures have distance at least $a>0$ from the center at a finite place $v$, the invariant Taylor series have bounded Gauss norm at $a$.
2. For deck group $G$ of order $N$, take the maximum of the $j$-th roots of the Gauss norms of the elementary symmetric functions of the translates. Call it $\beta$. [The orbit equation](../ZilberPink/ArithmeticJets/OrbitNorm.lean) gives the norm inequalities. For $f\ne0$, a term in an extremal symmetric sum gives a multiplier $y\ne0$ with $\beta(f)\beta(y)\le |N|_v^{-1}\beta(\sum_{g\in G}g(fy))$. The trace here is a sum of deck translates.
3. [A nearly extremal basis and its trace dual](../ZilberPink/ArithmeticJets/TraceDual.lean) control [successive derivatives](../ZilberPink/ArithmeticJets/Derivatives.lean). In the differentiated multiplication table the highest derivatives of the basis cancel after contraction with the dual. Taking the limit of the basis bound gives [bounded Taylor coefficients weighted by $(a|N|_v^3)^j$](../ZilberPink/ArithmeticJets/Radius.lean) on each sheet. At a prescribed field $L$, `order_radius` requires the frame and test function to have expansions defined over $L$.
4. [Reduction modulo two](../ZilberPink/ArithmeticJets/Levels.lean) leaves a kernel of order $2^b$, $b\le r^2(M-1)$. A [tower of quadratic steps](../ZilberPink/ArithmeticJets/Quadratic.lean) costs a factor $|4|_v$ per step. This gives radius $a|Q|_v$. [The product formula](../ZilberPink/ArithmeticJets/Heights.lean) converts the local rates to the height bound above.

## Which trace is read

For a finite list of loop classes, [Gaussian rational vertices](../ZilberPink/ArithmeticJets/Subdivision.lean) give short steps representing the specified classes throughout a neighborhood in a marked family. Consecutive vertices, including the initial and final base point, can be kept a uniform positive distance apart. [Intermediate lifts cancel](../ZilberPink/ArithmeticJets/Circuits.lean) even at finite truncation.

A [program](../ZilberPink/ArithmeticJets/Programs.lean) consists of fixed permutations and forward or backward loop instructions. One algebraic matrix and its inverse approximate both ideal operators with Euclidean error $O(2^{-d})$ for lengths $d,md$. An admissible reading supplies a conjugate cover and short paths realizing its labels. For a fixed alphabet, the restriction of the embedding to the field of entries and the tuple of deck labels have finitely many possibilities. This gives a common error constant over all admissible readings of a fixed program length.

On a **fixed** algebraic punctured plane with algebraic base point, [`trace_programs`](../ZilberPink/ArithmeticJets/Traces.lean) supplies readings for automorphisms preserving the plane and marking and fixing $i$. If the automorphism extends $g$, the crossing matrix acts at **$g^{-1}$** in the profinite substitution convention. For a word $w$ with image $\eta(w)$ in the profinite completion, the marked column paired with the integral row gives the completed trace of the original representation at $\alpha_{g^{-1}}(\eta(w))$ modulo $2^M$. This deck-label identity is exact. It gives no relation to the residue at $w$ without further hypotheses.

[`exists_pointed_programs`](../ZilberPink/ArithmeticJets/Wires.lean) applies this to any positive-rank integral variation on that line. It chooses a basis of the integral monodromy order starting with the identity. The rank $r$ in $Q$ is now the rank of this order. The marking works for every word. The centers, mode ratio $m$ and vertex bound $b_0$ can depend on the word. For a finite marking alphabet $T$, the loop, addition and return program has $1+3|T|$ instructions, or $2+3|T|$ including the covector operation. The extra instruction describes one sign of the experiment. These counts are independent of level and number of copies. Individual loop instructions act on the main labels by inverse transpose. For elements of the marking kernel, the loop, addition and return program implements a shear fixing the main labels. A change of labels identifies both signs of the shear and the covector reading. See [ADC §H3e](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14640).

## The two signs and the dimension counts

Let $E$ be the ideal shear and $g_0$ the marked covector operation. [`directed_approx`](../ZilberPink/ArithmeticJets/Registers.lean) applies $g_0$ to both blocks **after doubling**. Their targets are $g_0 E$ and $g_0 E^{-1}$, with the corresponding inverses as the inverse targets. Doubling the combined program would use $(g_0 E)^{-1}$ in the second block. The same permutation of both row blocks has determinant one and preserves the place bounds. `directed_bounds` constructs this matrix for the padded `pointedCode` with `pointedRow` applied after doubling. The field and offsets are chosen before the number of copies, padding and modes.

For the four endpoints reserve four pairs of upper-digit groups per external register. In each endpoint one group holds the actual upper digits. The lower digits, main labels and modes have zero placement. Write $t,s$ for the numbers of lower and upper digits, $M=t+s$, $w$ for the number of wires per register, $e$ for the number of external registers and $N=nB_0$ for the number of copies. Here $e=c+1\ge1$ and $n,B_0>0$. For $d>0$ the padded dimension is exactly

$$
(2d)^e 2^{Nw[M+e(t+8s)]}.
$$

Multiply log dimensions by $\lambda^2=1/N$. The sum over nonzero placements is at most $8ews\log 2$ already at finite $N$. In the total, the mode contribution tends to zero as $B_0\to\infty$ at fixed $n,e$, uniformly when $\lambda d$ is bounded. These are [counts for a concrete finite register](../ZilberPink/ArithmeticJets/Registers.lean). The bound holds for arbitrary real placements of the upper groups. The [padded row construction](../ZilberPink/ArithmeticJets/PaddedRows.lean) realizes these factor dimensions and identifies the active reading and spectator in each external slot.

## From programs to row matrices

[Row normalization](../ZilberPink/ArithmeticJets/Rows.lean) follows [ADC §H9a](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15903). It uses the rational scalar matrix $A$ of a full-row-rank subsystem. Pick columns $\pi$ giving an invertible minor. The normalized block at $i,j$ is

$$
(A_\pi^{-1}A)_{ij}\,V_{\pi(i)}^{-1}V_j.
$$

The pivot blocks form the identity. On a register $J$ the correction has determinant $\det(A_\pi)^{-|J|}$ at every complex embedding. `Program.Estimates.rows` numbers the doubled register while preserving the two approximations and the place bounds. `Thermal.Rows.operator_bound` and `finite_bound` bound the normalized matrix by an exponential with a fixed offset and slope $24k$ times a local rate in $d+\ell=(1+m)d$. Here $k$ bounds $|s_j|(b_0+1)$ for each column program $s_j$. `mean_rate` gives the exact weighted mean $H_0+\log Q$. No register dimension occurs in that slope.

Given a minimal modular plane over a totally complex number field and rational place normalization, the identity blocks supply both the [geometric pivot bound](ADELIC-SPECTRUM.md#geometric-costs-of-matrix-sectors) and the [local pivot bound](../ZilberPink/Spectrum/Volumes/Pivots.lean). The [constant-matrix estimate](MATRIX-VOLUMES.md) uses both. A [second use of the mode estimate](MATRIX-VOLUMES.md#the-tangent-lower-bound-for-dyadic-gates) proves agreement of the actual and ideal gate actions on tangent directions. Applying these results to Hodge states still requires the [outstanding trace estimates](TRACE.md#remaining-arithmetic-estimates), including the template probabilities and the identification of the sampled midpoint distances with the Hodge distances.
