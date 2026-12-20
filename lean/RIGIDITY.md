# When does a filtered connection descend?

On the affine complex line punctured at algebraic numbers, [descent of the unfiltered connection](ZilberPink/HiggsScalarFiltered.lean) suffices for the moving Lie system of any monodromy splitting. One may even [test the original connection](ZilberPink/ArithmeticRetractMoving.lean). This reduces an existence question in [the filtered descent tests](FRAMES.md#polynomial-equations-for-descent). It leaves descent of a general unfiltered connection open.

## Rigidity index and arithmetic descent of a connection

On a sphere with finitely many algebraic punctures including infinity, an integral polarized variation with irreducible complex monodromy and positive ordinary rigidity index has a logarithmic realization of its connection over the algebraic numbers. The basepoint may be transcendental. This is a sufficient arithmetic criterion from the ordinary loop matrices alone. In rank two, positive period and at most three punctures imply both hypotheses.

The index in `AffineLine.rigidityIndex` is twice the square of the rank minus the sum of the local centralizer codimensions in the full matrix algebra. The cost in `Fuchsian.Physical` is computed on the actual normalized splitting frame. Boundary evaluations give the normalized residue up to a change of basis and nonzero scalar, including the change of sign at infinity. Centralizers agree for the normalized logarithm and its exponential. Reading the logarithmic marking along a small circle gives the ordinary meridian in a changed basis, with reversed orientation at infinity. The resulting equality of costs holds even for complex punctures.

For two systems with the same splitting profile, the proof applies the differential comparison to global polynomial matrix sections. Lagrange interpolation cancels the finite boundary terms of the trace pairing against its term at infinity. A dimension inequality yields a nonzero horizontal map in at least one direction if the local similarity classes agree and the index is positive. The source has irreducible monodromy, so the kernel or image calculation makes this comparison invertible. No variation is required on the target system. The normalized spectra have rational eigenvalues. Thus coefficient conjugation preserves the local similarity classes, including their nilpotent block sizes, and the global arithmetic descent test applies.

For context, see [Katz, *Rigid Local Systems*, Theorem 1.1.2 and Corollary 1.1.3](https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf#page=19). The formal argument uses the centralizer expression directly. It does not prove the general equivalence of physical and cohomological rigidity.

The first filtered corollaries, `arithmetic_filtered_of_index` and `arithmetic_moving_of_index`, require a splitting adapted to the filtration with strictly separated degrees. The infinitesimal argument below removes that restriction. The index of an adjoint system may differ from the original index. The retract argument bypasses a second index test.

### Audit names

Under `ZilberPink.Fuchsian.Physical`

- `kernel_of_positive`, `comparison_of_similar`, `comparison_conjugate`
- `codim_log`, `codim_meridian`, `cost_eq_local`, `positive_iff_index`
- `arithmetic_of_index`, `arithmetic_rank_two`
- `arithmetic_filtered_of_index`, `arithmetic_moving_of_index`

## Infinitesimal rigidity on a punctured plane

Let a polarized variation be given on the affine line minus any finite set. Work in a local flat marking. A holomorphic section of filtration step p whose derivative still lies in step p defines a graded section killed by the Higgs field. A local maximum of its graded Hodge energy forces its projection to type p to be locally constant in the flat marking. The proof uses the first nonconstant term of a projected holomorphic lift and the polarization signs of the adjacent layers. Twisting by a nonvanishing holomorphic scalar gives a comparison principle for the logarithm of the energy wherever the energy is positive.

The global result takes an actual graded field with such lifts in the local markings. It requires the field energy to have subpower growth at each puncture and infinity. Precisely, multiplying any fixed natural power of the energy by the norm of the local boundary coordinate must give a continuous function vanishing at the end. Disk comparison forces constant energy, hence the field is flat and fixed by monodromy. For the endomorphism variation, a field of nonzero degree vanishes if the original system has full Lie monodromy or has irreducible complex monodromy.

In a global frame with connection matrix A, take a holomorphic matrix F whose covariant derivative F′−AF+FA lowers the filtration by at most one. At each end require that the local Betti endomorphism represented by F differ from a holomorphic endomorphism of the ramified logarithmic frame by a filtration-preserving endomorphism. The latter can be unbounded. The nilpotent exponential and Weil diagonal estimates bound the energies of all strictly negative components by powers of the logarithm. Under either monodromy condition, induction starting with the lowest Hodge degree proves that F preserves the filtration. This assertion concerns infinitesimal deformations and includes a local condition at every deleted point.

Audit names are `ZilberPink.Coordinates.HiggsGerm.Section.flat`, `Section.log_maximum`, `Field.transport`, `endVanishing_of_full`, `endVanishing_of_irreducible`, `TameAt.estimate`, and `ZilberPink.Fuchsian.Realization.preserves_of_infinitesimal`.

## Arithmetic filtration from the underlying connection

Let the base be the affine complex line minus a finite set of algebraic numbers. In `Fuchsian.ArithmeticConnection V` the given integral variation has a frame realization of its underlying connection with algebraic rational-function coefficients and logarithmic ends. The property imposes no arithmetic requirement on the filtration, the comparison with Betti coordinates, or any Lie bracket.

For the moving variation of any monodromy splitting, this unfiltered property is equivalent to an arithmetic presentation with coordinate filtration and arithmetic Lie bracket. For a general variation, arithmetic descent of the filtration from the underlying connection follows under `Coordinates.HiggsGerm.EndVanishing`, which holds for full monodromy Lie algebra or irreducible ordinary complex monodromy. These conclusions use a single global change of frame. They do not assert that the period matrices in Betti coordinates are algebraic.

In particular, irreducible complex monodromy and positive ordinary rigidity index suffice for arithmetic filtered realization. If these conditions hold for a moving variation they suffice for simultaneous bracket descent. No separation of splitting degrees is required. Rank two with positive period dimension and at most three punctures including infinity satisfies the filtered conclusion.

## The infinitesimal argument

The proof differentiates rational functions in their coefficients by derivations of ℂ over the field of algebraic numbers. At algebraic inputs the formal coefficient derivative agrees with the field derivative of the value. Density extends identities of holomorphic functions from these inputs. The proof never interchanges an abstract field operation with an analytic limit.

Use an arithmetic connection frame and a second frame adapted to the filtration. For their horizontal comparison G the coefficient derivative δG gives a holomorphic matrix (δG)G⁻¹. Its covariant derivative lowers the filtration by at most one. At each end, use the unipotent ramified frame and an algebraic disk parameter. A finite Laurent expansion replaces a meromorphic filtration-preserving gauge by a rational one up to a holomorphically invertible factor. A logarithmic equation with nonresonant residue differences then extends the derivative in the ramified frame modulo filtration-preserving matrices.

Infinitesimal rigidity now implies that (δG)G⁻¹ preserves the filtration. Subspaces stable under all such derivations are invariant under automorphisms fixing the algebraic numbers. The proof uses vectors of minimal support and the common-kernel characterization of algebraic numbers. This gives filtered horizontal comparisons with every arithmetic conjugate, first at algebraic parameters and then everywhere off the punctures. The existing orbit descent and bracket correction theorems produce the global arithmetic presentation.

The result leaves the existence of an arithmetic logarithmic connection for general integral systems open. It does not construct the arithmetic spread of an arbitrary variation over complex parameters.

### Declarations for inspection

```lean
#print axioms ZilberPink.ArithmeticDerivation.detects
#print axioms ZilberPink.ArithmeticDerivation.invariant_upper
#print axioms ZilberPink.ArithmeticDerivation.approximate_upper
#print axioms ZilberPink.ArithmeticDerivation.FieldComparison.tame
#print axioms ZilberPink.ArithmeticDerivation.ArithmeticComparison.vector
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.filtered
#print axioms ZilberPink.Fuchsian.FilteredLine.arithmetic_iff_connection
#print axioms ZilberPink.Fuchsian.Physical.filtered_of_index
#print axioms ZilberPink.Fuchsian.Physical.moving_of_index
#print axioms ZilberPink.Fuchsian.Physical.filtered_rank_two
```

## Moving arithmetic presentation from the original system

An unfiltered arithmetic logarithmic realization of the original variation on an algebraic punctured line suffices for an arithmetic presentation of its moving Lie variation, with coordinate filtration and arithmetic bracket. No irreducibility, positive rigidity index, or hypothesis about arithmeticity of the original filtration is needed in this implication.

The intermediate result is descent of the underlying connection under flat complex retracts. The inclusion and projection give rectangular horizontal maps. Logarithmic growth at every end makes their entries regular on the punctured line. After scalar conjugation, all pairs of maps still factor through the same arithmetic connection. At one fixed point, invertibility of the product of a projection with a fixed inclusion is open as a condition on the projection. A countable subcover suffices to compare all conjugates, and invertibility at one point propagates throughout the line by the local differential equation. Orbit descent therefore gives an arithmetic connection on the retract.

For a subsystem the two flat polarizations provide an adjoint that retracts the inclusion. Passing to endomorphisms preserves arithmetic covariance and the logarithmic end condition. Apply the retract argument to the moving Lie subsystem and then use the filtration and bracket descent theorem.

One consequence applies when the original complex monodromy is irreducible with positive ordinary rigidity index, even if its moving subsystem is reducible. At an algebraic base point this criterion gives both the dyadic adjoint return property and an arithmetic filtered Lie presentation. The two conclusions use separate proofs. No comparison identifying the two realizations at an arithmetic period is asserted.

```lean
#print axioms ZilberPink.Fuchsian.Retract.of_regular
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.retract
#print axioms ZilberPink.Fuchsian.ArithmeticConnection.presentation
#print axioms ZilberPink.Fuchsian.Physical.moving_of_original_index
#print axioms ZilberPink.Fuchsian.Physical.both_of_original_index
```
