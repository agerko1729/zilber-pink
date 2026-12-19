import ZilberPink.StripOperatorRay

/-!
# Polynomial bounds on a frozen ray after clearing all denominators
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix StepFrame RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

variable {w j : ℤ} {a : Fin r → ℤ} {τ : Equiv.Perm (Fin r)}
  {N : Fin k → Mat r} {z : Vec k} {m : Fin k → ℕ} {D : Chains (generator N (index m))} {L : Mat r}

theorem probe_growth (hn : Logs N) (hτ : ∀ i, a (τ i) = w - a i)
    (hL : D.LimitFiltration w a (action N z * L))
    {e : ℤ → ℤ} (hd : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop,
      ‖(matrix a τ p (action N (z + vertical n • index m) * L)).det‖^2 ≤ C * height n ^ e p)
    (q : Bool) (v : Vec r) (h : if q then v ∈ D.level j else j = 0) :
    Growth (fun n => (probe w a τ q (action N (z + vertical n • index m) * L)
      N (z + vertical n • index m)).mulVec v) ((∑ p ∈ levels a, e p) + j) := by
  let t := fun n => z + vertical n • index m
  let M := fun n => action N (t n) * L
  have hg : Growth (fun n => denominator a τ (M n)) (∑ p ∈ levels a, e p) := by
    apply growth_prod (levels a)
    intro p _
    obtain ⟨C,hC⟩ := hd p
    refine ⟨max C 1,one_pos.trans_le (le_max_right ..),?_⟩
    filter_upwards [hC,height_large.eventually (eventually_gt_atTop 0)] with n hc hh
    rw [norm_pow]
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (zpow_nonneg hh.le _))
  obtain ⟨U⟩ := WeilBand.exists_ray (hn.rational_ray m) (nilpotent_generator hn.commute hn.nilp _) hL
  obtain ⟨C,hC,h₁⟩ := hg
  obtain ⟨K,hK,h₂⟩ := ray_bound (z := z) U q v h
  refine ⟨C*K,mul_pos hC hK,?_⟩
  filter_upwards [h₁,h₂,U.split,height_large.eventually (eventually_gt_atTop 0)] with n ha hb hu hh
  rw [← mul_assoc,← anchor_action hn] at hu
  rw [probe_eq hτ hu,smul_mulVec,norm_smul,zpow_add₀ hh.ne',mul_mul_mul_comm]
  exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
