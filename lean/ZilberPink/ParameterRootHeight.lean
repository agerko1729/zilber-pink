import ZilberPink.ParameterRoot
import ZilberPink.ProjectiveHeight

/-!
# Deleted roots from projective coefficient height
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Polynomial Separation
namespace Equation

variable {L : CoeffField} [NumberField L] {d h : ℕ} {p : Polynomial L}

theorem monicData_of_height (hm : p.Monic) (hd : p.natDegree ≤ d)
    (hh : ∀ i, Height.mulHeight₁ (p.coeff i) ≤ (2:ℝ)^h) :
    MonicData L d (h*(d+1)) p := by
  have hu (i : ℕ) : ∃ N : ℕ, 0 < N ∧ N ≤ 2^h ∧ Clear L N h (p.coeff i : ℂ) :=
    clear_of_height (RingHom.id L) (hh i)
  obtain ⟨N,hn,hN,hc⟩ := common_denominator (s := Finset.range (d+1)) (fun i _ => hu i)
  rw [Finset.card_range] at hN
  refine ⟨hm,hd,⟨N,hn,hN,fun i => ?_⟩,fun i σ => ?_⟩
  · by_cases hi : i ≤ d
    · obtain ⟨v,hv,hv',_⟩ := hc i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      rwa [show v = p.coeff i from Subtype.ext hv] at hv'
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi)),mul_zero]
    simpa using isIntegral_algebraMap (A := L) (x := (0:ℤ))
  exact ((HeightBox.norm_embedding_le_mulHeight₁ σ _).trans (hh i)).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right h (by omega)))

theorem root_of_height {z : ℂ} (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (hh : Height.mulHeight (fun i : Fin (d+1) => p.coeff i) ≤ (2:ℝ)^h)
    (hz : p.eval₂ (algebraMap L ℂ) z = 0) :
    Clearing (Module.finrank ℚ L*d) (2*d+h*(d+1)) z := by
  let f := C p.leadingCoeff⁻¹ * p
  have hm : f.Monic := by
    change (C p.leadingCoeff⁻¹ * p).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
  have hf : f.natDegree ≤ d := (natDegree_C_mul_le _ _).trans hd
  have hv (i : ℕ) : Height.mulHeight₁ (f.coeff i) ≤ (2:ℝ)^h := by
    by_cases hi : i ≤ d
    · rw [show f = C p.leadingCoeff⁻¹ * p from rfl,coeff_C_mul,inv_mul_eq_div]
      exact (ProjectiveHeight.mulHeight₁_div_le (fun k : Fin (d+1) => p.coeff k)
        ⟨i,Nat.lt_succ_of_le hi⟩ ⟨p.natDegree,Nat.lt_succ_of_le hd⟩).trans hh
    rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (lt_of_not_ge hi)),Height.mulHeight₁_zero]
    exact one_le_pow₀ (by norm_num)
  apply (monicData_of_height hm hf hv).root
  unfold f
  rw [eval₂_mul,hz,mul_zero]

end Equation

end
end ZilberPink.Energy.Characters
