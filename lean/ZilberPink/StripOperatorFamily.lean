import ZilberPink.StripOperatorEntry

/-!
# A finite family of estimates with one threshold, constant and neighborhood
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

open Tower
variable {T : List (Index k)} {R : ℝ} {A : Type*} [Finite A]
  {f : A → Vec k → Vec d → ℝ} {e : A → Index k → ℤ}

theorem entry_family (h : ∀ a, Entry (f a) (e a) T R) :
    ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z y,
      down z = x.1 → admissible y B T → InStrip z y T R → ∀ a, f a z x.2 ≤ C * factor y (e a) T := by
  choose B C hB hC he using h
  obtain ⟨L,hL⟩ := (Set.finite_range B).bddAbove
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max L 2,max M 1,lt_of_lt_of_le (by norm_num) (le_max_right ..),one_pos.trans_le (le_max_right ..),?_⟩
  filter_upwards [eventually_all.mpr he] with x hx
  intro z y hz hy ht a
  have ha := admissible_mono hy ((hL (mem_range_self a)).trans (le_max_left ..))
  exact (hx a z y hz ha ht).trans (mul_le_mul_of_nonneg_right
    ((hM (mem_range_self a)).trans (le_max_left ..)) (factor_pos (e a) ha (zero_lt_one.trans (hB a))).le)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
