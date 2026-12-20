import ZilberPink.PlaneBundle
import ZilberPink.CauchyPlane

/-!
# A smooth exterior cutoff for a chart at infinity
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

theorem Atlas.exterior_cut (A : Atlas r) :
    ∃ (g : ℂ → ℂ) (R : ℝ), Field plane g ∧ tsupport g ⊆ A.U A.last ∧
      ∀ z, R < ‖z‖ → g z = 1 := by
  obtain ⟨b,hb⟩ := A.exterior
  let a := max b 0 + 1
  have ha : 0 ≤ a := by unfold a; positivity
  have hba : b < a := (le_max_left _ _).trans_lt (lt_add_one _)
  let g (z : ℂ) := 1 - (cut (‖z‖^2-a^2) : ℂ)
  have h : ContDiff ℝ ∞ g := contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
    (smooth_cut.comp ((contDiff_id.norm_sq ℝ).sub contDiff_const)))
  refine ⟨g,a+1,fun _ => h.contDiffAt,?_,fun z hz => ?_⟩
  · have he : tsupport g ⊆ {z | a ≤ ‖z‖} := by
      apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
      intro y hy
      change a ≤ ‖y‖
      by_contra! ht
      exact hy (by unfold g; rw [cut_one (by nlinarith only [ht,norm_nonneg y,ha])];norm_num)
    exact fun z hz => hb z (hba.trans_le (he hz))
  unfold g
  rw [cut_zero (by nlinarith only [ha,hz])]
  simp

end PlaneBundle
end
end ZilberPink.Coordinates
