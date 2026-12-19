import ZilberPink.FrameTaylorTruncation
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ZilberPink.CauchyJet

open Set Function Filter
open scoped Topology
noncomputable section


open Metric

open FrameTaylor
variable {I : Type} [Fintype I] {d : ℕ}

abbrev eu (u : I → ℂ) : EuclideanSpace ℂ I := WithLp.toLp 2 u

def row (u : Modes I d → ℂ) (j : Fin d) : EuclideanSpace ℂ I := eu (fun i => u (j,i))

theorem sum_sq (u : Modes I d → ℂ) : ‖eu u‖^2 = ∑ j, ‖row u j‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem row_le (u : Modes I d → ℂ) (j : Fin d) : ‖row u j‖ ≤ ‖eu u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),sum_sq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖row u i‖) (Finset.mem_univ j)

theorem norm_of_rows (u : Modes I d → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j, ‖row u j‖ ≤ B) : ‖eu u‖ ≤ (2:ℝ)^d * B := by
  have hd : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),sum_sq,mul_pow]
  calc
    _ ≤ ∑ _ : Fin d, B^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) _
    _ = (d:ℝ)*B^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hd.trans (by
      have h : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
      nlinarith)) (sq_nonneg _)

theorem analytic_eu {u : ℂ → I → ℂ} {z : ℂ} (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) z) :
    AnalyticAt ℂ (fun t => eu (u t)) z :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)).symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mpr hu)

end
end ZilberPink.CauchyJet
