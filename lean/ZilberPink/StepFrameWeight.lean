import ZilberPink.RayDegreeFactor

/-!
# Face weights of products and of individual coordinates
-/

namespace ZilberPink.Coordinates.JointCusp.StepFrame

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix SplitAnalytic
variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) (τ : Equiv.Perm (Fin r)) (p : ℤ) (L : Mat r)

open Tower
variable {k : ℕ} {T : List (Index k)} {y : Index k → ℝ} (hy : admissible y 1 T)

include hy

theorem factor_product (f g : Index k → ℤ) :
    factor y (fun I => f I + g I) T = factor y f T * factor y g T := by
  induction T with
  | nil => exact zpow_add₀ (zero_lt_one.trans_le hy).ne' _ _
  | cons I T ih =>
    have h₁ : 0 < y I := zero_lt_one.trans_le (first_ge hy)
    have h₂ := zero_lt_one.trans_le (first_ge hy.2)
    rw [factor,ih hy.2,factor,factor,zpow_add₀ (div_pos h₁ h₂).ne']
    ring

theorem factor_comp {f g : Index k → ℤ} (h : ∀ I ∈ T ++ [Finset.univ], f I ≤ g I) :
    factor y f T ≤ factor y g T := by
  induction T with
  | nil => exact zpow_le_zpow_right₀ hy (h _ (by simp))
  | cons I T ih =>
    have hr := (one_le_div (zero_lt_one.trans_le (first_ge hy.2))).mpr hy.1
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp h
    exact mul_le_mul (zpow_le_zpow_right₀ hr h₁) (ih hy.2 h₂)
      (factor_pos _ hy.2 zero_lt_one).le (zpow_nonneg (zero_le_one.trans hr) _)

theorem factor_height (t : Fin k) (n : ℕ) (ht : T.Pairwise (· ⊆ ·)) :
    factor y (fun I => if t ∈ I then (n:ℤ) else 0) T = height y T t ^ n := by
  let b := RayDegree.cut {t} (fun _ => n)
  have he : (fun I => (RayDegree.deg b I : ℤ)) = fun I => if t ∈ I then (n:ℤ) else 0 := by
    funext I
    simp [b,RayDegree.cut,RayDegree.deg]
  rw [← he,← RayDegree.mon_factor _ hy ht]
  simp [b,RayDegree.mon_cut]
end
end ZilberPink.Coordinates.JointCusp.StepFrame
