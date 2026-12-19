import ZilberPink.RayDegreeFactor

/-!
# One fixed polynomial in the height of the first excessive face absorbs all later excess
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} (y : Index k → ℝ) (N : ℕ)

def cost : Option (Index k) → ℝ
  | none => 1
  | some I => y I ^ N

variable {y N} {T : List (Index k)} {a : Ex k} {ν : Index k → ℤ}

theorem cost_bound (hd : ∀ I, (deg a I : ℤ) ≤ ν I + N) (hy : admissible y 1 T) :
    factor y (fun I => deg a I) T ≤ factor y ν T * cost y N (crossing ν a T) := by
  have ha (L : List (Index k)) (h : admissible y 1 L) :
      factor y (fun I => deg a I) L ≤ factor y ν L * y (first L)^N := by
    simpa only [factor_add ν (N:ℤ) h zero_lt_one,zpow_natCast] using factor_le hd h
  induction T with
  | nil =>
    rw [crossing]
    split
    · exact ha [] hy
    rename_i hh
    rw [cost,mul_one]
    exact zpow_le_zpow_right₀ hy (le_of_not_gt hh)
  | cons I T ih =>
    rw [crossing]
    split
    · exact ha _ hy
    rename_i hh
    rw [factor,factor,mul_assoc]
    have hr := (one_le_div (zero_lt_one.trans_le (first_ge hy.2))).mpr hy.1
    exact mul_le_mul (zpow_le_zpow_right₀ hr (le_of_not_gt hh)) (ih hy.2)
      (factor_pos _ hy.2 zero_lt_one).le (zpow_nonneg (zero_le_one.trans hr) _)

theorem crossing_height {I : Index k} (hy : admissible y 1 T) (h : I = Finset.univ ∨ I ∈ T) :
    1 ≤ y I ∧ y I ≤ y (first T) ∧ ∀ i ∈ I, y I ≤ height y T i := by
  induction T with
  | nil =>
    rcases h with rfl | hh
    · exact ⟨hy,le_rfl,fun _ _ => le_rfl⟩
    simp at hh
  | cons J T ih =>
    by_cases he : I = J
    · subst J
      exact ⟨first_ge hy,le_rfl,fun i hi => (height_first (T := I::T) i hi).ge⟩
    obtain ⟨h₁,h₂,h₃⟩ := ih hy.2 (h.imp_right fun hh => (List.mem_cons.mp hh).resolve_left he)
    refine ⟨h₁,h₂.trans hy.1,fun i hi => ?_⟩
    rw [height]
    split
    · exact h₂.trans hy.1
    exact h₃ _ hi
end
end ZilberPink.Coordinates.JointCusp.RayDegree
