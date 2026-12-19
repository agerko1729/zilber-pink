import ZilberPink.ACZBelow
import ZilberPink.ACVControl
import ZilberPink.ACDWeight

/-!
# Bounds for the integral quotients in a nilpotent grading
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module WeightDescent

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) {y : ℝ}

def totalLength := ∑ s, ‖D.B s‖

theorem length_nonneg : 0 ≤ D.totalLength := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_squared_le (v : Vec r) : ‖v‖^2 ≤ D.normSq 1 v * D.totalLength^2 := by
  have he : D.normSq 1 v = ∑ s, ‖D.B.coord s v‖^2 := by simp [normSq]
  have hp : 0 ≤ D.normSq 1 v := by rw [he]; positivity
  have hh : ‖v‖ ≤ Real.sqrt (D.normSq 1 v) * D.totalLength := by
    conv_lhs => rw [← D.B.sum_repr v]
    rw [totalLength,Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [norm_smul,← Basis.coord_apply]
    refine mul_le_mul_of_nonneg_right ((Real.le_sqrt (norm_nonneg _) hp).mpr ?_) (norm_nonneg _)
    rw [he]
    exact Finset.single_le_sum (fun t _ => sq_nonneg ‖D.B.coord t v‖) (Finset.mem_univ s)
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by rw [mul_pow,Real.sq_sqrt hp])

theorem cutoff_bound (hy : 1 ≤ y) (k : ℤ) (u : Vec r) :
    y^k * D.normSq 1 ((D.cutoff (k-1)).mulVec u) ≤ D.normSq y u := by
  rw [normSq,normSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [_root_.one_zpow,one_mul,cutoff,D.graded_coord]
  by_cases h : k-1 < D.grade s
  · rw [if_pos h,one_mul]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hy (by omega)) (sq_nonneg _)
  rw [if_neg h,zero_mul,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  positivity

theorem bottom_bound : ∃ b : ℕ, ∀ y : ℝ, 1 ≤ y → ∀ u, D.normSq 1 u ≤ y^b * D.normSq y u := by
  obtain ⟨k,hk⟩ := (Set.finite_range D.grade).bddBelow
  refine ⟨k.natAbs,fun y hy u => ?_⟩
  rw [normSq,normSq,Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hs := hk (Set.mem_range_self s)
  rw [_root_.one_zpow,← mul_assoc,← zpow_natCast y k.natAbs,← zpow_add₀ (zero_lt_one.trans_le hy).ne']
  exact mul_le_mul_of_nonneg_right
    (show 1 ≤ y ^ ((k.natAbs:ℤ)+D.grade s) from by
      simpa only [_root_.zpow_zero] using zpow_le_zpow_right₀ hy
        (show (0:ℤ) ≤ (k.natAbs:ℤ)+D.grade s by omega)) (sq_nonneg _)

theorem integral_below (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (K : ℝ) :
    ∃ b : ℝ, ∀ y : ℝ, b < y → ∀ v, Integral v → D.normSq y v ≤ K → D.Below 0 v := by
  obtain ⟨a,ha,hi⟩ := D.integral_cutoff hr 0
  refine ⟨max 1 (‖a‖^2 * D.totalLength^2 * K),fun y hy v hv hb => ?_⟩
  obtain ⟨hy,hy'⟩ := max_lt_iff.mp hy
  let u := (D.cutoff 0).mulVec v
  have ht := (D.cutoff_bound hy.le 1 v).trans hb
  rw [_root_.zpow_one,sub_self] at ht
  have he : y * ‖a • u‖^2 < y := calc
    _ = (y * ‖a‖^2) * ‖u‖^2 := by rw [norm_smul,mul_pow,mul_assoc]
    _ ≤ (y * ‖a‖^2) * (D.normSq 1 u * D.totalLength^2) :=
      mul_le_mul_of_nonneg_left (D.norm_squared_le _) (by positivity)
    _ = (‖a‖^2 * D.totalLength^2) * (y * D.normSq 1 u) := by ring
    _ < _ := (mul_le_mul_of_nonneg_left ht (by positivity)).trans_lt hy'
  have hh : ‖a • u‖^2 < 1 := (mul_lt_mul_iff_right₀ (zero_lt_one.trans hy)).mp (by simpa only [mul_one] using he)
  have hi' := hi v hv
  rw [smul_mulVec] at hi'
  have hz := hi'.eq_zero_of_lt_one (show ‖a • u‖ < 1 by nlinarith only [hh])
  exact (D.cutoff_zero 0 v).mp ((smul_eq_zero.mp hz).resolve_left ha)

end
end ZilberPink.Coordinates.WeightEstimate.Chains
