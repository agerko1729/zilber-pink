import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

/-!
# Bounds for the nodal product on concentric and punctured disks
-/

namespace ZilberPink.RatioLog

noncomputable section

variable {S : ℕ}

def node (i : Fin S) : ℂ := i.val

theorem node_le (i : Fin S) : ‖node i‖ ≤ S := by
  rw [node,Complex.norm_natCast]
  exact Nat.cast_le.mpr i.isLt.le

private theorem node_dist {i j : Fin S} (h : j ≠ i) : 1 ≤ ‖node j-node i‖ := by
  have hi : j.val ≠ i.val := fun he => h (Fin.ext he)
  have hh := Complex.abs_re_le_norm (node j-node i)
  change |(j.val:ℝ)-i.val| ≤ _ at hh
  refine le_trans ?_ hh
  rcases lt_or_gt_of_ne hi with hl | hl
  · have hp : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hl
    linarith [neg_le_abs ((j.val:ℝ)-i.val)]
  have hp : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
  linarith [le_abs_self ((j.val:ℝ)-i.val)]

def nodal (S T : ℕ) (z : ℂ) := (∏ i : Fin S, (z-node i))^T

theorem analytic_nodal (S T : ℕ) (z : ℂ) : AnalyticAt ℂ (nodal S T) z :=
  (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_id.sub analyticAt_const).pow T

theorem nodal_ne (T : ℕ) {z : ℂ} (h : ∀ i : Fin S, 0 < ‖z-node i‖) : nodal S T z ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => norm_pos_iff.mp (h i))

theorem upper_nodal (T : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2*S) : ‖nodal S T z‖ ≤ (4*S:ℝ)^(S*T) := by
  rw [nodal,norm_pow,norm_prod,pow_mul]
  apply pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  calc
    _ ≤ ∏ _i : Fin S, (4*S:ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
      linarith only [hz,norm_sub_le z (node i),node_le i,Nat.cast_nonneg (α:=ℝ) S]
    _ = _ := by simp

theorem outer_nodal (T : ℕ) {z : ℂ} (hz : ‖z‖ = 16*S) : (8*S:ℝ)^(S*T) ≤ ‖nodal S T z‖ := by
  rw [nodal,norm_pow,norm_prod,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = ∏ _i : Fin S, (8*S:ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
      linarith only [hz,norm_sub_norm_le z (node i),node_le i,Nat.cast_nonneg (α:=ℝ) S]

theorem inner_nodal (T : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2) {z : ℂ} {i : Fin S}
    (hz : ‖z-node i‖ = ρ) : ρ^T ≤ 2^(S*T)*‖nodal S T z‖ := by
  have hd (j : Fin S) (hj : j ≠ i) : 1 ≤ 2*‖z-node j‖ := by
    have h := norm_sub_le (z-node i) (z-node j)
    rw [show z-node i - (z-node j) = node j-node i by ring,hz] at h
    linarith [node_dist hj]
  have h : ρ ≤ ∏ j : Fin S, 2*‖z-node j‖ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hz]
    refine (show ρ ≤ 2*ρ by linarith).trans (le_mul_of_one_le_right (by positivity) ?_)
    exact Finset.one_le_prod fun j hj => hd j (Finset.mem_erase.mp hj).1
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [nodal,norm_pow,norm_prod,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ hρ.le h T

end
end ZilberPink.RatioLog
