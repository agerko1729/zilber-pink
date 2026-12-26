# Scope of the Lean formalization

**The general conjecture remains unproved in this repository.** The [manuscript](../integral-zilber-pink.pdf) proposes a proof conditional on comparison results in three OpenAI preprints. Lean proves geometric reductions, counting bounds and special cases. It has no proof of `ZilberPink.Coordinates.BKU.Conjecture` without further mathematical premises.

For the shortest route to the outstanding questions, read [the theorem and equivalent tests](THEOREM.md). To inspect the declarations and their axioms, start with [CheckBKU.lean](CheckBKU.lean). A theorem can use only Lean’s standard axioms and still have an unproved estimate among its explicit hypotheses. The [topic index](docs/README.md) links to proofs and records those hypotheses.

## Which locus does the conjecture count?

The [formal target](ZilberPink/BKUStatement.lean) follows [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4). It takes a smooth irreducible complex quasi-projective base $B$ in projective coordinates and a polarizable integral variation of one pure weight. The rank is unrestricted. The period map $\Phi$ is proper at the chosen neat integral level, which contains monodromy, has finite index in the integral generic group and lies in the real identity component.

For an irreducible closed $Z\subseteq B$, write $a(Z)$ for the dimension of the generic Mumford–Tate orbit of the Hodge filtration and $p(Z)$ for the dimension of the period image. A special subvariety is maximal among those with the same generic group, compared by parallel transport. Lean proves an equivalent [component criterion using Hodge subdomains](ZilberPink/BKUSpecialClosure.lean).

A special $Z$ qualifies if either

- $a(Z)-p(Z)<a(B)-p(B)$, including when $p(Z)=0$, or
- every point of $\Phi(Z)$ is singular in $\Phi(B)$ at the same level.

The conjecture says that only finitely many qualifying members are **maximal** under inclusion. Lean identifies these with the maximal irreducible closed subvarieties of their union. It proves that the union cannot be the whole base. Zariski closedness of the union remains open.

### Comparison still needed

The [sheaf constructions](docs/SHEAVES.md) encode the integral lattice, local flat markings and reduced analytic function germs. They include comparisons with algebraic local rings on the coordinate models. An equivalence with the usual category of polarizable pure integral variations on arbitrary bases has yet to be formalized.

For a proper period map the images are closed. In the [broader analytic formulation](docs/QUOTIENT.md), regularity is tested in the **classical closure** of the whole period image, at points actually attained on $Z$. Singularity can depend on the level. Some allowed levels extend outside the rational points of the generic group.

[Bakker, Brunebarbe and Tsimerman, Theorem 1.1 and §6.1](https://arxiv.org/pdf/1811.12230), give an algebraic factorization with a closed analytic immersion in their setting. Given a dominant such factorization in coordinates, Lean identifies the reduced analytic spaces and both atypicality tests. Existence at every allowed level remains a separate requirement of the [algebraic statement](ZilberPink/AlgebraicZilberPink.lean).

## A global bound and two missing arithmetic steps

Set $e(Z)=a(Z)-\dim Z$. A member is **source-optimal** in a closed input $Y$ if every strict irreducible enlargement inside $Y$ has larger $e$. Let $D(Z)$ be the least positive denominator of the polarization-orthogonal projector onto the full Mumford–Tate Lie algebra on the integral endomorphism lattice, evaluated at a point of maximal group dimension in $Z$.

The [global counting theorem](docs/GLOBAL-COUNTS.md) bounds the sum of projective degrees of source optima with $D(Z)\le H$ by $C_\varepsilon H^\varepsilon$ for every $\varepsilon>0$ and $H\ge1$. The constant may depend on the variation and input. The bound for source and period optima requires neither properness nor simplicity. For maximal atypical members of the whole base it applies with a proper period map at a domain level containing monodromy. The guide compares this cutoff with the tensor cutoff in [Urbanik, Theorem 1.10](https://arxiv.org/pdf/2512.04491#page=4). A polynomial estimate for $D(Z)$ in terms of a single tensor witnessing atypicality has yet to be proved here.

The [two tests that remove the cutoff](THEOREM.md#the-route-through-the-counting-theorem) concern conjugates and projector denominators of isolated optimal points. The [reduction to fully moving systems](docs/MOVING-POINTS.md) and [known conjugation cases](docs/CONJUGATION.md#what-remains) narrow their scope.

Field degree here is the joint degree of the point’s affine chart coordinates over the coefficient field. Projective degree in the counting theorem measures intersections with linear sections. Lean proves that conjugation preserves period dimension and the orbit dimension $m$ contributed by connected monodromy after fixing suitable coefficients. Both dimensions vanish at points, where $a$ can be positive. Lean proves invariance of $a$ for [systems with $p(B)=m(B)$ and certain sums of their pullbacks](docs/CONJUGATION.md#full-hodge-orbit-dimension), even with stationary summands. The [frozen-fiber test](docs/MOVING-PERIODS.md) leads to the fully moving point test by taking direct sums on Cartesian powers, then slicing on a different base.

## The manuscript, section by section

**§1 · Statement and strategy.** Lean proves [equivalences with geometric non-density](docs/GEOMETRIC.md) and [isolated-point estimates](docs/ISOLATION.md). Each would suffice in full generality. The [level reduction](docs/LEVELS.md) requires finiteness when the generic Hodge Lie algebra has adjoint level at most two and a separate high-level closedness statement. The latter concerns the union of all proper special members when each nonzero rationally simple ideal of connected monodromy has adjoint Hodge level at least three.

[The tensor formalization](docs/ADELIC-SPECTRUM.md) gives spectral comparison and the complete CAT(0) extension for both ordinary and modular spectral points. Existence of a modular Euclidean plane is equivalent to **failure** of a specified four-leg blocked comparison over the rationals. This failure remains unproved here.

The [two-leg height bound](docs/LOCAL-PRICES.md) holds over every number field. For more legs over a totally complex field, a minimal modular plane suffices for [height exclusion](docs/LOCAL-PRICES.md#from-the-square-estimates-to-height-exclusion). The [contribution of shared labels](docs/LOCAL-PRICES.md#contribution-of-shared-labels) gives a [stationary comparison](docs/LOCAL-PRICES.md#stationary-prices) with exact direct sums, a product inequality in expectation and a height bound for the total expected gap. With rational place normalization the same law proves the [bridge inequality](docs/LOCAL-PRICES.md#the-bridge-inequality) and the [constant-matrix estimate in Appendix A.1](docs/TRACE.md#mean-absolute-error-of-a-constant-matrix-test). Plane existence and the Hodge trace comparison remain open in Lean.

**§2 and Appendix A · Integral characters.** On any fixed complex marked punctured line, an independent [correspondence argument](docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) proves finite orbit of the whole 2-adic trace function in rank at most two and in rank three with a rationally isotropic polarization. It extends to some systems of higher rank through the moving Lie algebra. It does not identify the marked action with that of a varying family in §6.

The [trace argument](docs/TRACE.md) constructs pointed systems from semisimple integral matrix representations of positive rank and reduces congruence to estimates comparing two collections of embeddings. [The same arithmetic operators](docs/ARITHMETIC-JETS.md) approximate the finite-cover readings simultaneously at admissible embeddings. Given a minimal modular plane, the [volume estimates](docs/MATRIX-VOLUMES.md) give simultaneous selection under numerical and probability hypotheses. For four labels of a common register, bounds on the layout and on each gate and its inverse yield the endpoint and tail estimates needed for the comparison of squared midpoint distances. At each place a [common dyadic circuit in each segment](docs/MATRIX-VOLUMES.md#the-tangent-lower-bound-for-dyadic-gates) gives an ideal lower bound in the tangent cone. The Hodge realization and equality of the two spectator corrections remain open. The marked coefficient uses the ordinary trace of the original matrix representation. Taking the regular representation’s trace can change multiplicities. The open comparison in Lemma 2.2 concerns a first discrepancy at digit $t$ modulo $2^{t+s}$. Under its packet, proximity, height and precision hypotheses, with Hodge data from one side, it requires $s=o(\log k)$.

**§3 · Energy on curves.** Lean proves the [reciprocal-energy inequality and lifting criterion](docs/ENERGY.md) for marked punctured lines. A discrete argument gives weak subharmonicity of $-1/E$ where the infimum $E$ of the whole-cover energy over finite-energy equivariant $C^1$ metrics is positive. The manuscript cites Kim, Wan and Zhang for related work on closed surfaces. The hyperbolic $1$-Lipschitz bound on $\log E$ in §3.1 remains unproved in Lean. For nearby Hodge characters a [polynomial precision threshold](docs/ENERGY.md#which-hypotheses-have-been-removed) already suffices to identify the integral and reduced covers. Applying this result along approximating curves still requires arithmetic control of the configurations and reduced orbits.

**§4 · Arithmetic realization.** Lean constructs the [moving adjoint and its Betti representation](docs/REALIZATION.md). Character extension uses a finite orbit and comparison of geometric images. Construction of a pure arithmetic étale realization on one model at every required level remains open.

**§5 · Filtered descent.** [Descent of a given flat filtered Lie comparison](docs/DESCENT.md) is proved. Producing that comparison from Betti and étale data remains open. In Lemma 5.4 the scalar test must apply to flags of constant step dimensions before taking an image whose rank can jump.

**§6 · Complex parameters.** Lean proves [local results for differential equations](docs/LEAVES.md) and [quantitative separation estimates](docs/PARAMETERS.md). [Finite integral trace orbits](docs/TRACE.md#one-word-at-a-time) have a uniform size bound at fixed rank and number of fiber generators. Finiteness on approximating curves still does not establish finiteness for the full parameter group.

**§7 · The total space.** The manuscript uses [Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2) to extend a rational variation after finite base change. The invariant lattice on the total space can differ from the prescribed fiber lattice. Lean proves [transfer between existing variations](docs/REALIZATION.md). Producing the total-space variation with compatible Betti, filtered de Rham and étale realizations remains open.

**§8 · Optimal subvarieties.** [Uniform component bounds and passage to complex inputs](docs/COMPARISON.md) are checked. The passage uses external powers to treat inputs with complex coefficients once arithmetic finiteness holds on the ambient powers. For this route, one must find suitable moving realizations with finiteness on their powers. The stronger comparison premise for every system on every arithmetic base [is false](ZilberPink/BKUPowerObstruction.lean). Some estimates restricted to optima already imply their finiteness and arithmetic descent, so they need independent proofs.

**§9 · Fixed factors and atypicality.** Lean proves the [fixed-part decomposition](docs/MOVING.md) and [geometric reduction](docs/GEOMETRY.md). It treats the whole base and the Zariski-closed preimage of singular periods as separate inputs. Finiteness on the requisite inputs still depends on the open estimates.

## Examples and sources

Unconditional results include [elliptic pairs](docs/CM.md), [modular André–Oort](docs/ANDRE-OORT.md) and [prescribed isogeny classes](docs/MODULAR-ORBITS.md). An [unconditional polynomial denominator estimate](docs/MODULAR-SECTIONS.md) applies to powers of rational linear forms in Legendre invariant coordinates. The [worked examples](docs/EXAMPLES.md) include a nonempty numerical atypical locus.

Appendix B and the [manuscript review](../REVIEW.md) identify the exact revisions of OpenAI’s *Adelic comparison for tensors and Hodge filtrations*, *Monodromy and algebraic relations among periods* and *Effective Zilber–Pink for mixed Shimura varieties*. The library does not certify these preprints or assume them as axioms. The [OpenAI](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean) and [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/projects/15-zilber-pink/index.html) Shimura formalizations are independent projects. Neither is a dependency of this library.
