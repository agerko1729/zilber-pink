import ZilberPink.ParameterPair

/-!
# A single field extension for each deleted value
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial Separation
namespace Equation

variable {L : CoeffField} [NumberField L] {p : Polynomial L} {z : ℂ}

theorem field_of_root (hm : p.Monic) (hz : p.eval₂ (algebraMap L ℂ) z = 0) :
    ∃ (J : CoeffField) (_ : NumberField J), L ≤ J ∧ z ∈ J ∧
      Module.finrank ℚ J ≤ Module.finrank ℚ L * p.natDegree := by
  have hi : IsIntegral L z := ⟨p,hm,hz⟩
  let E := IntermediateField.adjoin L ({z} : Set ℂ)
  have : FiniteDimensional L E := IntermediateField.finiteDimensional_adjoin (by simpa using hi)
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ L E
  let J := E.restrictScalars ℚ
  have : FiniteDimensional ℚ J := inferInstanceAs (FiniteDimensional ℚ E)
  have : NumberField J := NumberField.of_module_finite ℚ J
  have he : Module.finrank L E ≤ p.natDegree := by
    rw [show Module.finrank L E = _ from IntermediateField.adjoin.finrank hi]
    exact natDegree_le_of_dvd (minpoly.dvd L z hz) hm.ne_zero
  have hj : Module.finrank ℚ J = Module.finrank ℚ E := rfl
  rw [← Module.finrank_mul_finrank ℚ L E] at hj
  refine ⟨J,inferInstance,fun x hx => E.algebraMap_mem ⟨x,hx⟩,?_,hj.le.trans (Nat.mul_le_mul_left _ he)⟩
  exact IntermediateField.subset_adjoin L _ (mem_singleton z)

end Equation

end
end ZilberPink.Energy.Characters
