import ZilberPink.SpinLiftCriterion
import ZilberPink.SpinLiftCircuit
import ZilberPink.ScottGenerators

/-!
# Finite monodromy tests in rank three on arbitrary punctured lines

One may omit any one letter of the circuit, in particular infinity.
Projectively unipotent matrices need no additional test on the
polarization.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

open PathCover Infinitesimal.Equations.Filtered ScottMotion RiemannCover.Inertia
variable {n : ℕ} {x : Space P} (c : MeridianCircuit (planePoint x) n) (k : Fin n)

private theorem circuit_entry (i : Fin n) : (V.loopChange x (circuitLoop c i)).l =
    V.loopMatrices (classicalLine P) (planePoint x) (c.loop i) := by
  rw [Variation.loopChange_left (A:=ThreePointOptima.base P)]
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  rw [←planeLoops_matrix,show planeLoops x (circuitLoop c i) = c.loop i from e.apply_symm_apply _]

theorem omits_of_square_meridians (hq : Isotropic (V.Q x))
    (h : ∀ i, i ≠ k → TraceSquare (V.loopMatrices (classicalLine P) (planePoint x) (c.loop i)))
    (w : punctured P) : OmitsDisks V w := by
  apply omits_of_generators hq (V.closure_meridians_except c k) _ w
  rintro _ ⟨i,hi,rfl⟩
  rw [Function.comp_apply,circuit_entry c]
  exact h i hi

theorem omits_of_projective_meridians
    (h : ∀ i, i ≠ k → ProjectiveUnipotent (V.loopMatrices (classicalLine P) (planePoint x) (c.loop i)))
    (w : punctured P) : OmitsDisks V w := by
  apply omits_of_projective_unipotents (V.closure_meridians_except c k) _ w
  rintro _ ⟨i,hi,rfl⟩
  rw [Function.comp_apply,circuit_entry c]
  exact h i hi

theorem omits_of_unipotent_meridians
    (h : ∀ i, i ≠ k → IsNilpotent (V.loopMatrices (classicalLine P) (planePoint x) (c.loop i) - 1))
    (w : punctured P) : OmitsDisks V w :=
  omits_of_projective_meridians c k (fun i hi => projective_of_unipotent (h i hi)) w

theorem integral_spectra_of_meridians
    (h : ∀ i, i ≠ k → ProjectiveUnipotent (V.loopMatrices (classicalLine P) (planePoint x) (c.loop i)))
    {A : ℂ → Mat 3} (C : Realization V A) (hA : LogarithmicEnds P A) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_projective_meridians c k h (defaultMark P))

theorem realization_of_meridians
    (h : ∀ i, i ≠ k → ProjectiveUnipotent (V.loopMatrices (classicalLine P) (planePoint x) (c.loop i))) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (omits_of_projective_meridians c k h (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare
