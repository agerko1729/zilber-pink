import ZilberPink.HodgeResidueExponential
import ZilberPink.HodgeResidueSpectrum
import ZilberPink.ACQPlane

/-! Untwisting in the coordinate of the original punctured disk. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Filter Matrix NormedSpace Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d : ℕ} {T : Mat d} (D : Data T)

theorem Data.analytic_P (x : ℂ) : AnalyticAt ℂ D.P x :=
  Finset.analyticAt_fun_sum _ fun _ _ => (analyticAt_id.pow _).smul analyticAt_const

theorem Data.analytic_phase (x : ℂ) : AnalyticAt ℂ (phase D.L) x := by
  change AnalyticAt ℂ (fun z => phase D.L z) x
  simp_rw [D.phase_L,D.phase_part,div_eq_mul_inv]
  refine analytic_matrix_mul ?_ ((phase_analytic D.nilp _).comp (analyticAt_id.fun_mul analyticAt_const))
  exact Finset.analyticAt_fun_sum _ fun _ _ =>
    (analyticAt_cexp.comp (analyticAt_id.fun_mul analyticAt_const)).smul analyticAt_const

structure Puncture (w : ℤ) (a : Fin d → ℤ) (Q : Matrix (Fin d) (Fin d) ℚ)
    (H : ℂ → Mat d) (k : ℝ) (D : Data T) : Prop where
  ramified : Halfplane w a Q H k D.m D.N
  shift : ∀ z ∈ upper, T * H (z + ((1 * stride k : ℝ) : ℂ)) = H z

theorem normalized_mul (H : ℂ → Mat d) (k : ℝ) (m : ℕ) (z : ℂ) :
    normalized H k 1 ((m:ℂ)*z) = normalized H k m z := by
  unfold normalized logParameter
  congr 1
  push_cast
  ring

variable {w : ℤ} {a : Fin d → ℤ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {H : ℂ → Mat d} {k : ℝ} {D : Data T}

def frame (D : Data T) (H : ℂ → Mat d) (k : ℝ) (t : ℂ) : Mat d :=
  phase D.L (logCoord t) * diskFrame H k 1 t

variable (h : Puncture w a Q H k D)
include h

theorem Puncture.every_branch {t z : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1)
    (he : Complex.exp (turn*z) = t) : phase D.L z * normalized H k 1 z = frame D H k t := by
  have hh : ∀ x, ‖Complex.exp x‖ ≤ 1 →
      phase D.L (turn⁻¹ * (x+turn)) * H (logParameter k 1 (x+turn)) =
        phase D.L (turn⁻¹*x) * H (logParameter k 1 x) := by
    intro x hx
    rw [mul_add,inv_mul_cancel₀ turn_ne,phase_add,show phase D.L 1 = T by simp [phase,D.exp_L],
      show logParameter k 1 (x+turn) = _ from logParameter_translate ..,Nat.cast_one,mul_assoc,
      h.shift _ (logParameter_mem h.ramified.pos 1 hx)]
  have hs := periodic_of_exp (F := fun x => phase D.L (turn⁻¹*x) * H (logParameter k 1 x))
    hh (he.symm ▸ ht') (he.trans (Complex.exp_log ht).symm)
  simpa only [inv_mul_cancel_left₀ turn_ne,normalized,frame,logCoord,diskFrame,Function.comp_apply] using hs

theorem Puncture.frame_power {t : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) :
    frame D H k (t^D.m) = D.P t * phase D.N (logCoord t) * diskFrame H k D.m t := by
  have hp : ‖t^D.m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht'
  have he : Complex.exp (turn*((D.m:ℂ)*logCoord t)) = t^D.m := by
    rw [mul_left_comm,Complex.exp_nat_mul,exp_turn_logCoord ht]
  rw [← h.every_branch (pow_ne_zero _ ht) hp he,D.phase_power,exp_turn_logCoord ht,
    normalized_mul,normalized_logCoord]

theorem Puncture.det_frame {t : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) : (frame D H k t).det ≠ 0 := by
  have hp : ‖Complex.exp (Complex.log t)‖ ≤ 1 := by rw [Complex.exp_log ht]; exact ht'
  rw [frame,det_mul]
  exact mul_ne_zero (phase_det _ _) (h.ramified.horizontal _ (logParameter_mem h.ramified.pos 1 hp)).1.basis

end
end ZilberPink.Coordinates.HodgeMinors.Residue
