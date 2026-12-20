import ZilberPink.TraceEvidenceDefect

/-!
# The cost of an ordinary segment only depends on its fundamental frame
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Track

variable {a b : ℂ}

def mass (H : Track A B a b) : ℝ := ∫ t in (0:ℝ)..1, ‖H.err t‖

theorem mass_nonneg (H : Track A B a b) : 0 ≤ H.mass :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

theorem estimate (hu : ∀ t ∈ Icc (0:ℝ) 1, Fundamental A U (path a b t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℂ → Mat r) (H : Track A B a b),
      (∀ s ∈ Icc (0:ℝ) 1, ContinuousAt B (path a b s)) →
      ‖pull (U b) (H.value 1) - pull (U a) (H.value 0) - moment U B a b‖ ≤ K * H.mass := by
  let f := fun s : ℝ => ‖(U (path a b s))⁻¹‖ * ‖U (path a b s)‖
  have hf : ContinuousOn f (Icc 0 1) :=
    ((inverse_continuous hu).norm.mul (frame_continuous hu).norm).mono Icc_subset_uIcc
  obtain ⟨D,hd⟩ := isCompact_Icc.bddAbove_image hf
  let K := max 1 D
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),fun B H hb => ?_⟩
  rw [H.defect hu hb,mass,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (H.error_integrable hu).norm (H.integrable.norm.const_mul K) ?_)
  intro t ht
  let M := U (path a b t)
  have hk : ‖M⁻¹‖ * ‖M‖ ≤ K := (hd ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  calc
    ‖M⁻¹ * H.err t * M‖ ≤ (‖M⁻¹‖ * ‖H.err t‖) * ‖M‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖M⁻¹‖ * ‖M‖) * ‖H.err t‖ := mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)

end Track
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
