# Filtered descent in §5

[Section 5.3 of the manuscript](../main.tex) uses a scalar test to descend configurations in a fiber. The Lean theorems in `ZilberPink.OrbitDescent` characterize exactly when the configurations admit algebraic coordinates. **Applying this criterion to generated Hodge flags still requires an arithmetic proof of the scalar test.**

## A common change of basis

Take a finite-dimensional complex space $U=\mathbb C^\iota$ and any family of subspaces $W_j\subseteq U^{\oplus\nu_j}$, each with finitely many copies. Let $K=\overline{\mathbb Q}\subset\mathbb C$. Write $A^{\oplus\nu_j}$ for the action of the same matrix $A$ on every copy. Lean proves the equivalence of the following statements.

1. The [alternating scalar tests](ZilberPink/OPSubspaces.lean) hold on the Plücker lines of the $W_j$.
2. For every $\sigma\in\operatorname{Aut}(\mathbb C/K)$ there is **one** $A_\sigma\in\mathrm{GL}(U)$ such that $A_\sigma^{\oplus\nu_j}W_j=\sigma W_j$ for every $j$.
3. There is **one** $A\in\mathrm{GL}(U)$ such that every $A^{\oplus\nu_j}W_j$ admits a basis with entries in $K$.

[`configurationRatios_plucker_iff_move`](ZilberPink/OPDiagram.lean) and [`configurationRatios_plucker_iff_algebraic`](ZilberPink/OPFrame.lean) take independent column presentations. [`pluckerRatios_iff_basis`](ZilberPink/OPSubspaces.lean) proves independence of the column bases. The common change of basis may have complex entries. The family may be infinite.

To include arrows $T_i\colon W_{s(i)}\to W_{t(i)}$, add their graphs to the family. [`pluckerRatios_diagram_iff`](ZilberPink/OPArrows.lean) gives simultaneous conjugacy respecting every arrow. [`exists_algebraic_diagram`](ZilberPink/OPDescent.lean) gives a common basis change in which every object has an algebraic basis and every arrow sends vectors with algebraic coordinates to vectors with algebraic coordinates.

## Which scalars are tested?

The [tensor criterion](ZilberPink/ODCriterion.lean) applies to a family of nonzero lines in sums of copies of tensor powers of $U$. For each finite subfamily take a tensor product of its generators and then any tensor power of that product. Call the resulting vector $x$. List its components in the various copies, permuted in every possible way on the tensor slots. For any two length-$l$ selections from the list, form their alternating tensors $v$ and $w$. [`AlgebraicRatios x`](ZilberPink/OWAlgebraic.lean) requires

$$
v\ne0,\qquad w=\lambda v \quad\Longrightarrow\quad \lambda\in K.
$$

Proportionality is tested on the **whole vectors**. [Their coordinates](ZilberPink/OWPolynomial.lean) are homogeneous determinant polynomials. [`alternate`](ZilberPink/OWAlternating.lean) realizes each test as a signed sum of slot permutations on a selected copy of a common tensor power. These maps commute with the ambient action.

## Why one matrix suffices

* [Replace one column of an independent list](ZilberPink/OWRatios.lean). Each expansion coefficient is such a proportionality scalar. Arithmetic conjugation therefore preserves all linear relations with their coefficients fixed.
* [Interpolate the permuted lists](ZilberPink/OWSchur.lean) and average over permutations. [Expanding powers of sums](ZilberPink/OWSymmetric.lean) puts the averaged operator in the span of tensor powers. This proves the needed consequence of Schur–Weyl duality directly.
* [Compare the orbit equations in all degrees](ZilberPink/ODOrbit.lean). Specialization with nonzero determinants gives an invertible transformation. [Noetherianity](ZilberPink/ODIncidence.lean) handles infinite families. [Equivariance](ZilberPink/OWNecessary.lean) gives the converse.
* [A finite subfamily determines the common stabilizer](ZilberPink/ODFrame.lean). Specialize its orbit to algebraic coordinates. The remaining lines in the same frame are then fixed projectively by every arithmetic automorphism. [Normalize a nonzero minor](ZilberPink/OPNormalized.lean) to recover an algebraic column basis.

## The two measurements in Lemma 5.4

At a special value $a$ of the scalar parameter, a top line dies in the filtered image. The [image weight jump](ZilberPink/FlagRank.lean) gives some $n\in\mathbb N$ such that the exact integer weight at $n-a$ is strictly larger. This includes the other steps of the filtration. The [size comparison](ZilberPink/ODSeparation.lean) is formulated after the common terms cancel. For weights $w_0,w_1$ it requires a fixed $c>0$ and, at every precision $\varepsilon>0$, two fractions $u,v$ satisfying

$$
c\le u,\qquad |u-v|\le\varepsilon,\qquad |uw_0-vw_1|\le\varepsilon.
$$

These inequalities imply $c|w_0-w_1|\le (1+|w_1|)\varepsilon$, hence equality. If they hold for every reflected parameter under the assumption that $a$ is transcendental, the jump rules that assumption out. [`WedgeComparison`](ZilberPink/ODWeights.lean) asks for this comparison at the two exact image flags for each proportional pair. It is [equivalent to algebraicity of the ratios](ZilberPink/ODReverse.lean). Its comparison clause is vacuous when the scalar is algebraic.

The manuscript uses [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, arithmetic specialization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L8512-L8525). This theorem concerns sizes on specializing disks and explicitly allows a diagram to have none. The Lean proof does **not** construct the requisite presentations and disks, obtain a positive active fraction or justify substitution before taking the second residue at a rank drop. It uses no axiom for the preprint. Proving `WedgeComparison` for the actual generated flags is an open part of the project.

## Horizontal jets

[Inverse interpolation](ZilberPink/OJVandermonde.lean) in [§5.3](../main.tex) takes distinct nodes $a_i$, a holomorphic frame $B$ with $h$ independent columns at zero and a scale $u(s)/s\to1$. On $l$ copies it applies the inverse of $((a_i u(s))^j)_{i,j}$ to the direct sum of the column spaces of $B(a_i s)$. [`Jet.interpolation_basis` and `Jet.plucker_specialization`](ZilberPink/OJPlucker.lean) give basis columns and nonzero Plücker representatives converging to those of the [submodule of jets of all holomorphic sections](ZilberPink/OJModule.lean) modulo $z^l$. Its complex dimension is $lh$.

For rational nodes, [`Jet.rational_jet_line`](ZilberPink/OJLinearMap.lean) gives a fixed rational linear map acting on the tensor product of the input Plücker vectors and the powers of $u$. If $u$ is holomorphic, [`Jet.rational_specialization`](ZilberPink/OJSpecialization.lean) factors the output as $s^m v(s)C(s)$ with $v$ a holomorphic unit and $C(0)$ the nonzero jet representative. These results apply to a Hodge step given in flat coordinates. They do not construct the generated Hodge systems or prove that their highest steps specialize with the required type.

[Membership in the analytic germ](ZilberPink/OGSection.lean) is equivalent to membership of every truncated jet in the corresponding space on every line through zero with direction in $K^d$. The section representing the jet may vary with the order. Apply an analytic row annihilating the subspace and use the product rule at the center. [The identity theorem and density](ZilberPink/OGDirections.lean) allow the directional radii to vary as well.

For two [conjugate rational differential equations](ZilberPink/OURational.lean) with conjugate initial values, Lean identifies the derivatives of [rational expressions](ZilberPink/OUHorizontal.lean) in the given analytic solutions. [Transport into flat coordinates](ZilberPink/OGTransport.lean) uses the product rule, the equation $T'=TC$ and $T(0)=1$. Only coefficients at the center are conjugated. No continuity of field automorphisms is required.

[`Jet.germ_map_of_comparison`](ZilberPink/OGComparison.lean) requires the scalar test on all jet spaces jointly with the auxiliary diagram, full column rank at the center, and [the rational presentations and analytic solutions](ZilberPink/OUGerms.lean) on each algebraic line. It gives one invertible matrix that respects the auxiliary spaces and identifies each moving subspace with its counterpart as an analytic germ. When the list of steps is finite these identities hold on a common neighborhood.

## Specializing isomorphisms

A nonempty [countable union of projections](ZilberPink/OCFamily.lean) of complex polynomial zero sets with principal open constraints has a point in $K^n$ if the union is stable under every automorphism over $K$. For each coordinate either the projection of some piece [contains an open disk](ZilberPink/OCFiber.lean) or the union has countable projection. In the latter case [every value is algebraic](ZilberPink/OCBasis.lean). Fix an algebraic value and repeat in the fiber.

[`System.invariant_iff_model`](ZilberPink/OBModel.lean) applies this argument to a family of [linear and bilinear operations](ZilberPink/OBSystem.lean) depending polynomially on finitely many parameters. Isomorphisms and their inverses must lie in a prescribed algebra of operators with countably many vector-space generators. The family and the allowed operators must admit the [conjugation actions](ZilberPink/OBConjugate.lean). Under these assumptions invariance of the isomorphism class is equivalent to the existence of an isomorphic member with algebraic parameters. The isomorphism itself may have complex coefficients.

**The connection on the original base still has to be put in such a family.** The local comparison does not yet imply global horizontal isomorphisms. The rigidity on the suspension, regular singular comparison, recovery of the monodromy Lie subconnection under conjugation, descent from a cover, logarithmic extension and compatibility with the Betti anchor in §5.4 remain open in Lean.
