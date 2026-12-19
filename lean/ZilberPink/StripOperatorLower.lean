import ZilberPink.StripOperatorTests
import ZilberPink.StepFrameWeight

/-!
# A corresponding lower bound for a product of determinants
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

open Tower

def Lower (T : List (Index k)) (R : ℝ) (g : Vec k → Vec k × Vec d → ℂ) (e : Index k → ℤ) :=
  ∃ B C : ℝ, 1 < B ∧ 0 < C ∧ ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z y, down z = x.1 →
    admissible y B T → InStrip z y T R → factor y e T ≤ C * ‖g z x‖

theorem zero_factor (T : List (Index k)) (y : Index k → ℝ) :
    factor y (fun _ => 0) T = 1 := by
  induction T with
  | nil => simp [factor]
  | cons I T ih => simp [factor,ih]

theorem Lower.prod {T : List (Index k)} {R : ℝ} {A : Type*} (S : Finset A)
    {g : A → Vec k → Vec k × Vec d → ℂ} {e : A → Index k → ℤ}
    (h : ∀ p ∈ S, Lower T R (g p) (e p)) :
    Lower T R (fun z x => ∏ p ∈ S, g p z x) (fun I => ∑ p ∈ S, e p I) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨2,1,by norm_num,one_pos,by simp [zero_factor]⟩
  | insert p S hp ih =>
    obtain ⟨B,C,hB,hC,hc⟩ := h p (Finset.mem_insert_self ..)
    obtain ⟨D,L,hD,hL,hl⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    refine ⟨max B D,C*L,hB.trans_le (le_max_left ..),mul_pos hC hL,?_⟩
    filter_upwards [hc,hl] with x h₁ h₂
    intro z y hz hy ht
    have hy' := admissible_mono hy (hB.le.trans (le_max_left ..))
    simp only [Finset.sum_insert hp,Finset.prod_insert hp,factor_product hy',norm_mul]
    rw [mul_mul_mul_comm]
    exact mul_le_mul (h₁ _ _ hz (admissible_mono hy (le_max_left ..)) ht)
      (h₂ _ _ hz (admissible_mono hy (le_max_right ..)) ht) (factor_pos _ hy' zero_lt_one).le
      (mul_nonneg hC.le (norm_nonneg _))
end
end ZilberPink.Coordinates.JointCusp.StripOperator
