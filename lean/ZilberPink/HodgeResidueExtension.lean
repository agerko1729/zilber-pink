import ZilberPink.HodgeResidueBranch
import ZilberPink.HodgeRamifiedFlag
import ZilberPink.ACHExtension

/-! The filtration in the normalized logarithmic frame extends across the puncture. -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Filter Matrix NormedSpace Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {d : ℕ} {T : Mat d} {w : ℤ} {a : Fin d → ℤ} {Q : Matrix (Fin d) (Fin d) ℚ}
    {H : ℂ → Mat d} {k : ℝ} {D : Data T}

theorem Puncture.extension (h : Puncture w a Q H k D) :
    ∃ F : ℂ → Mat d, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (F t).det ≠ 0 ∧ ∀ p, step a (F t) p = step a (frame D H k t) p := by
  obtain ⟨G,hG,_,he⟩ := h.ramified.extension
  apply flag_of_power D.pos (analytic_matrix_mul (D.analytic_P _) hG)
  filter_upwards [eventually_disk,he] with t ht hg
  have hp : ‖t^D.m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht.2.le
  refine ⟨?_,h.det_frame (pow_ne_zero _ ht.1) hp,fun p => ?_⟩
  · rw [det_mul]
    exact mul_ne_zero (D.P_det ht.1) hg.1
  have hs (A B : Mat d) : step a (A * B) p = A.mulVec '' step a B p := columnSpace_mul ..
  rw [h.frame_power ht.1 ht.2.le,hs (D.P t * _),← hg.2 p,← hs,← mul_assoc,
    mul_assoc (D.P t),← phase_add,add_neg_cancel,phase,zero_smul,exp_zero,mul_one]

theorem Puncture.extension_every_branch (h : Puncture w a Q H k D) :
    ∃ F : ℂ → Mat d, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (F t).det ≠ 0 ∧ ∀ z, Complex.exp (turn*z) = t → ∀ p,
        step a (phase D.L (-z) * F t) p = step a (normalized H k 1 z) p := by
  obtain ⟨F,hF,h₀,he⟩ := h.extension
  refine ⟨F,hF,h₀,?_⟩
  filter_upwards [eventually_disk,he] with t ht hg
  refine ⟨hg.1,fun z hz p => ?_⟩
  have hs (A B : Mat d) : step a (A * B) p = A.mulVec '' step a B p := columnSpace_mul ..
  rw [hs,hg.2 p,← h.every_branch ht.1 ht.2.le hz,← hs,← mul_assoc,phase_neg_mul,one_mul]

end ZilberPink.Coordinates.HodgeMinors.Residue
