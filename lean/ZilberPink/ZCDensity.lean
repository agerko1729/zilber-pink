import ZilberPink.ZCField
import ZilberPink.ZCEstimate

/-!
# An integrable majorant for the local end metric
-/

namespace ZilberPink.Energy.Hermitian.EndSheets

open Set Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {r : ℕ} {ρ : F →* Mat r} {c : ℂ} {U : Set ℂ} (D : EndSheets X c U) (P : Peripheral (ρ D.a))

theorem form_density (hc : c ∉ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, X.z p ∈ U → density (D.form P p) (X.z p) ≤ C * endBound c (X.z p) := by
  obtain ⟨C, hC, h⟩ := P.density_bound (max 1 D.B)
  refine ⟨C, hC, fun p hp => ?_⟩
  have he : X.z p ≠ c := fun hh => hc (hh ▸ hp)
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨g, a, hf, hg, hv, hr⟩ := D.form_chart P hp
  have hs := depth_one_le c (X.z p)
  have hj : ContDiffAt ℝ 1 (fun w => P.model (depth c w) (g w)) (X.z p) :=
    P.model_smooth.contDiffAt.comp _ ((depth_smooth he).prodMk hg)
  rw [hf, density_pull (unit_rep ρ a) (P.pos_model (zero_lt_one.trans_le hs) hv)
    (hj.differentiableAt one_ne_zero)]
  exact h _ _ _ _ ((depth_smooth he).differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)
    hs hv hd ((depth_bound he).trans (div_le_div_of_nonneg_right (le_max_left ..) hd.le))
    (hr.trans (div_le_div_of_nonneg_right (le_max_right ..) hd.le))

end ZilberPink.Energy.Hermitian.EndSheets
