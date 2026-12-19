import ZilberPink.RayDegreeCrossing

/-!
# Monomials telescope over successive height ratios
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} {y : Index k → ℝ} {T : List (Index k)}

theorem nested_first {I : Index k} (h : (I::T).Pairwise (· ⊆ ·)) : I ⊆ first T := by
  cases T with
  | nil => exact Finset.subset_univ _
  | cons J T => exact (List.pairwise_cons.mp h).1 J (List.mem_cons_self ..)

theorem mon_factor (a : Ex k) (hy : admissible y 1 T) (ht : T.Pairwise (· ⊆ ·)) :
    mon (height y T) a = factor y (fun I => deg a I) T := by
  induction T with
  | nil => simp only [mon,height,factor,deg,Finset.prod_pow_eq_pow_sum,zpow_natCast]
  | cons I T ih =>
    have hh : height y (I::T) = along I (height y T) (height y T) (y I/y (first T)) := by
      funext i
      rw [height,along]
      split
      · rename_i h
        rw [height_first _ (nested_first ht h),mul_div_cancel₀ _ (zero_lt_one.trans_le (first_ge hy.2)).ne']
      rfl
    rw [hh,mon_along,← mon_split,ih hy.2 (List.pairwise_cons.mp ht).2,factor,zpow_natCast,mul_comm]

theorem factor_le {a b : Index k → ℤ} (h : ∀ I, a I ≤ b I) (hy : admissible y 1 T) :
    factor y a T ≤ factor y b T := by
  induction T with
  | nil => exact zpow_le_zpow_right₀ hy (h _)
  | cons I T ih =>
    have hr := (one_le_div (zero_lt_one.trans_le (first_ge hy.2))).mpr hy.1
    exact mul_le_mul (zpow_le_zpow_right₀ hr (h _)) (ih hy.2)
      (factor_pos _ hy.2 zero_lt_one).le (zpow_nonneg (zero_le_one.trans hr) _)
end
end ZilberPink.Coordinates.JointCusp.RayDegree
