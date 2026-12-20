import ZilberPink.RatioLogCell
import ZilberPink.RatioLogSiegel

/-!
# Initial interpolation equations and a uniform zero test
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

namespace Costs

variable {K : Type} [Field K] [NumberField K] {α β : K} {k m L : ℕ} (C : Costs α β k m)
include C

theorem auxiliary {S T : ℕ} (hL : L ≤ 2^m) (hr : 6*Module.finrank ℚ K*(S*T) < L*L) :
    ∃ c : Grid L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ 2^(2*m+RowCost L k m S T+3)) ∧
      ∀ s < S, ∀ r < T, table α β c s r = 0 := by
  let a := fun (j : Fin S × Fin T) (i : Grid L) =>
    (C.denom L j.1.val j.2.val:K)*cell α β j.1.val j.2.val i
  have ha (j : Fin S × Fin T) (i : Grid L) : Sized (a j i) (2*m+RowCost L k m S T) := by
    apply (C.size_cell hL _ _ _).mono
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold RowCost
    gcongr
    · exact j.2.isLt.le
    exact j.1.isLt.le
  have hj : Fintype.card (Grid L) ≤ 2^(2*m+RowCost L k m S T) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    refine (Nat.mul_le_mul hL hL).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c,hc,hb,he⟩ := exists_small_kernel a ha hj (by simpa [Grid] using hr)
  refine ⟨c,hc,hb,fun s hs r hr => ?_⟩
  have h := he (⟨s,hs⟩,⟨r,hr⟩)
  have ht : (C.denom L s r:K)*table α β c s r = 0 := by
    rw [table,Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => mul_left_comm ..).trans h
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr (C.denom_pos ..).ne')

theorem zero_test (σ : K →+* ℂ) (hL : L ≤ 2^m) {c : Grid L → ℤ} {H s r : ℕ} (hc : ∀ i, |c i| ≤ 2^H)
    (h : (2:ℝ)^((2*m+(H+RowCost L k m s r))*(Module.finrank ℚ K+1))*‖table (σ α) (σ β) c s r‖ < 1) :
    table α β c s r = 0 := by
  have hx := C.size_table hL hc s r
  let D := 2*m+(H+RowCost L k m s r)
  have hn : (C.denom L s r:ℝ) ≤ 2^D := by
    refine (show (C.denom L s r:ℝ) ≤ 2^RowCost L k m s r by exact_mod_cast C.denom_le L s r).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (by unfold D; omega)
  have hh : (C.denom L s r:K)*table α β c s r = 0 := by
    apply hx.eq_zero σ
    rw [map_mul,map_natCast,map_table,norm_mul,Complex.norm_natCast,← mul_assoc]
    apply lt_of_le_of_lt _ h
    change (2:ℝ)^(D*Module.finrank ℚ K) * (C.denom L s r:ℝ) * _ ≤ (2:ℝ)^(D*(Module.finrank ℚ K+1))*_
    rw [Nat.mul_add,mul_one,pow_add]
    gcongr
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (C.denom_pos ..).ne')

end Costs

end
end ZilberPink.RatioLog
