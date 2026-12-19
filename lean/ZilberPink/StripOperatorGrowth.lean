import ZilberPink.WeilBandRay

/-!
# Bounds from a rescaled limit along a nilpotent ray
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

open WeilBand
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℕ → E}

def Growth (f : ℕ → E) (j : ℤ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ‖f n‖ ≤ C * height n ^ j

theorem growth_of_limit {j : ℤ} (h : Limit (fun n => (height n:ℂ)^(-j) • f n)) : Growth f j := by
  obtain ⟨x,hx⟩ := h
  refine ⟨‖x‖+1,by positivity,?_⟩
  filter_upwards [hx.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
    height_large.eventually (eventually_gt_atTop 0)] with n hn hp
  rw [norm_smul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,_root_.zpow_neg,inv_mul_eq_div] at hn
  exact (div_le_iff₀ (zpow_pos hp _)).mp hn.le

theorem growth_prod {U : Type*} (S : Finset U) {g : U → ℕ → ℂ} {e : U → ℤ}
    (h : ∀ p ∈ S, Growth (g p) (e p)) : Growth (fun n => ∏ p ∈ S, g p n) (∑ p ∈ S, e p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert p S hp ih =>
    obtain ⟨C,hC,h₁⟩ := h p (Finset.mem_insert_self ..)
    obtain ⟨D,hD,h₂⟩ := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
    refine ⟨C*D,mul_pos hC hD,?_⟩
    filter_upwards [h₁,h₂,height_large.eventually (eventually_gt_atTop 0)] with n h₁' h₂' hn
    rw [Finset.prod_insert hp,Finset.sum_insert hp,norm_mul,zpow_add₀ hn.ne',mul_mul_mul_comm]
    exact mul_le_mul h₁' h₂' (norm_nonneg _) (by positivity)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
