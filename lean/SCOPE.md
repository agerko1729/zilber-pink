# What the Lean files establish

Section numbers refer to the [manuscript](../integral-zilber-pink.pdf). The [review](../REVIEW.md) and Appendix B give the sources of the mathematical arguments.

## Geometric target

The Lean statement has been written in coordinates so it can be inspected without assuming an arithmetic realization of the variation.

- [Base.lean](ZilberPink/Base.lean) uses complex projective points given by nonzero vector representatives, with the relative Zariski topology defined by polynomial equations. Smoothness uses local analytic inverse charts in projective coordinate ratios. [Subvariety.lean](ZilberPink/Subvariety.lean) uses Mathlib’s nonempty irreducible closed sets. Source dimension is their height in the inclusion order. The smoothness condition requires finite height. [ProjectiveTopology.lean](ZilberPink/ProjectiveTopology.lean) proves that points are closed and the topology is Noetherian, using the equations of the embedding.
- [Hodge.lean](ZilberPink/Hodge.lean) gives an atlas with locally constant integral transition matrices, a rational polarization and a pure splitting at every point. The matrices obey the cocycle identities. The descending filtration must admit holomorphic frames satisfying Griffiths transversality along analytic plots. The pure splitting can vary nonholomorphically.
- [Period.lean](ZilberPink/Period.lean) defines the point group by intersecting rational algebraic subgroups containing the Hodge torus. Tangents are derivatives of holomorphic arcs. The group test counts independent directions and the domain test counts them modulo the stabilizer of the entire filtration. Both tests use a maximum over the subvariety. The period test asks for a holomorphic plot with injective flag differential. The rank tests stop at the square of the lattice rank. [PeriodZero.lean](ZilberPink/PeriodZero.lean) proves that changing bases cannot give a fixed flag a positive period dimension.
- [Defect.lean](ZilberPink/Defect.lean) uses signed differences. With source dimension $d$, domain dimension $a$ and period dimension $p$, optimality uses $a-d$ and numerical atypicality uses $a-p$. Specialness tests equality on nested subvarieties in the whole base. The group label in the coordinate model is its dimension.

The conclusion asks for finitely many maximal members, coverage of the entire locus by these members, and closedness. It is asserted first for the numerical condition and then for its union with the class of special subvarieties contained in a closed input. There is no positive-period-dimension proviso.

[PointGroup](ZilberPink/PointGroup.lean), [Conjugation](ZilberPink/Conjugation.lean) and [Atlas](ZilberPink/Atlas.lean) prove that the point group is a rational algebraic subgroup, that rational changes of marking conjugate it, and that the group and domain tests are independent of the chart used at a point.

### Unconditional cases of the coordinate conclusion

- [Constant](ZilberPink/Constant.lean) constructs a constant variation from polarized data. [Atlas](ZilberPink/Atlas.lean) also allows any two point splittings to be related by a rational change of marking. [TateType](ZilberPink/TateType.lean) covers all variations with a single Hodge type, including rank one.
- [Curve](ZilberPink/Curve.lean) proves the conclusion on smooth bases of dimension at most one with $a(S)\le p(S)$. A proper subvariety is a point, so its period defect is nonnegative. Thus the numerical class is empty. Proper closed inputs are finite and the whole input has a greatest special member.
- [DomainBound](ZilberPink/DomainBound.lean) bounds $a$ by the number of pairs of columns with strictly increasing Hodge index. In rank two $a\le 1$, giving the preceding curve result as soon as $p(S)>0$.

### Comparison still needed

There is no Lean equivalence with the standard formulation by variations and Mumford–Tate domains. It would require the equivalence of the atlas with the usual local system and filtration, the interpretation of the rank tests on singular subvarieties, and identification of the maximum point-group test with generic group dimension. In particular, equal dimensions detect equality of **nested connected** generic groups in compatible markings. Equal dimensions of unrelated groups do not identify them.

The coordinate target allows **any** closed input for the second class. To obtain the singularity clause of the paper one must construct the reduced period image in the original arithmetic quotient and prove that the preimage of its singular locus is algebraic. The Lean lemma about a continuous preimage applies only after these objects and properties have been supplied.

## Checked proof structure

| Paper | Lean entry points | What still has to be supplied |
| --- | --- | --- |
| §2 and Appendix A | [Trace](ZilberPink/Trace.lean) proves the Gram-matrix recovery for pointed systems over the 2-adic integers, the loss of precision, and a bound for the reduced tuple orbit. [Entropy](ZilberPink/Entropy.lean) proves a lower bound on the conditional entropy for the digit model and the limiting contradiction from a transport estimate. | Arithmetic returns, comparison at one Hodge embedding on a growing digit band, the Hodge measurement calculus and the estimate for volumes in Appendix A. |
| §3 | [Energy](ZilberPink/Energy.lean) contains the short-word argument, the bound along chains of disks, the threshold for a single family and an eventual lifting theorem. [FamilyData](ZilberPink/Energy/Family.lean) displays the required estimates. | Construction of harmonic minimizers, the analytic variation and exhaustion argument, uniform estimates at punctures, the construction of the chains and cutoff functions, and the size of the reduced orbit. |
| §4 | [Arithmetic](ZilberPink/Arithmetic.lean) constructs an action on the span of group matrices from invariant traces, then treats Lie brackets, an invariant lattice and the group-theoretic steps in removing inertia. | Nondegeneracy of the trace pairing in the application, identification of the tangent Lie algebra, Galois invariance, specialization over an integral model and purity. |
| §5 | [Scalar](ZilberPink/Scalar.lean) proves the reflection argument for finite polynomial tests and the deduction from equality of the two weights. [FlagRank](ZilberPink/FlagRank.lean) constructs the matrix pencils from a filtered subspace and proves the jump for its graded quotients using minors. | Construction of the seeds, arithmetic specialization on disks before the de Rham realization exists, equality of the two exact weights, rigidity and descent. |
| §§6–7 | [Transport](ZilberPink/Energy/Transport.lean) gives finite-orbit transfer under pullback, marking transport and passage from subgroups of finite index. | Approximation by curves, local non-abelian Hodge loci, a quantitatively separated parameter, the Esnault–Kerz extension and the path-geometric presentation on the total space. |
| §8 | [Tangents](ZilberPink/Tangents.lean), [Comparison](ZilberPink/Comparison.lean), [FiberPower](ZilberPink/FiberPower.lean) and [Transfer](ZilberPink/Transfer.lean) handle rank-nullity, the size contradiction, the uniform bound in complex fibers, and changes of input and defect. [HeightBox](ZilberPink/HeightBox.lean) and [Chow](ZilberPink/Chow.lean) count polynomial descriptions with bounded coefficients. | Existence and estimates for comparison representatives, algebraicity of Hodge loci, recovery by Chow forms and the relation between coefficient bounds and projective Weil height, joint orbit dimensions and the family’s component bounds. |
| §9 | [Filtered](ZilberPink/Filtered.lean) and [Fixed](ZilberPink/Fixed.lean) treat strict filtered maps and simple Lie factors. [Reduction](ZilberPink/Reduction.lean) composes the conditional results of §§8–9 for the coordinate target. | Construction of the subquotient from the moving variation and its fibers, the dimension estimates on analytic germs and the singular-image comparison. |

### Logical dependencies

The general counting lemma alone can rephrase the problem. [`exists_comparison_iff_finite`](ZilberPink/Comparison.lean) proves that existence of `Comparison` with completely free algebraic class and cost is equivalent to finiteness of the optima.

In `AmbientReduction`, the class is fixed once the projective coordinates are given. We use an incidence test on tuples of hyperplanes through a point. Coefficients of the test polynomial satisfy nonzero integer equations of bounded degree and coefficient size. Every polynomial with algebraic coefficients belongs to some such finite set. The supplied cost must control these descriptions on the eligible loci. The auxiliary cost is also a fixed function. `Chow.Estimates.comparison` derives the bounded-cost finiteness and rank inequalities used by `Comparison`. This does not identify either cost with the geometric cost in the paper. The estimates are still substantial hypotheses on the optima.

Read the fields of `Chow.Estimates` carefully. The first rank estimate forces an optimum to equal an enlargement given by polynomial incidence. A second estimate, along a filter, identifies a low-complexity enlargement with the optimum. The two subpower bounds then contradict the definition of the scale as the maximum of the two costs. **Proving these estimates for a general family is open here.**

The conclusion `Comparison.finite` on one high fiber power feeds into `FiberPower.uniform_fiber_optima`. An order embedding for the graph and a strictly increasing projection for the cover then give `AmbientReduction.finite`. This is used twice in `Coordinates.conclusion_of_obligations`. These applications are to the whole base and to the closed input for the second class of exceptions.

The results of §§2–7 and the fixed-factor lemmas are available separately. They have not been assembled into a construction of `Obligations`. There is no global hypothesis or type class instance silently providing this record.

### Related formal work

The [OpenAI Shimura formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean) treats degree bounds and effective listing. Its [polarized-family interface](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/Transport/PolarizedVariation.lean) extends an arithmetic system. The [Alpöge–Anonymous–Claude project](https://math.mit.edu/~drew/alpoge-anon-claude/projects/15-zilber-pink/index.html) has pure and mixed Shimura statements. Neither project is a dependency of this Lean library. The proofs here do not certify all of the OpenAI comparison preprints cited in the manuscript.
