import ZilberPink.StripOperatorTranslate

/-!
# The frozen parameters lie in any prescribed neighborhood of the corner
-/

namespace ZilberPink.Coordinates.JointCusp.StripOperator

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix RayDegree WeightEstimate
open scoped Matrix.Norms.Elementwise
variable {k d r : ℕ}

theorem tube {P : Vec k × Vec d → Prop} (h : ∀ᶠ x in 𝓝 0, P x) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B δ : ℝ, 1 < B ∧ 0 < δ ∧ ∀ z, OnStrip z R B → ∀ u, ‖u‖ ≤ δ → ∀ I,
      P (RayDegree.freeze I (arg z u)).1 := by
  obtain ⟨ε,he,hp⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨B,hB,_,he'⟩ := threshold (half_pos he) 0 0
  refine ⟨B,ε/2,hB,half_pos he,fun z hz u hu I => hp ?_⟩
  have ha := freeze_box I (hz.box hR (zero_le_one.trans hB.le) (he' _ le_rfl).1 hu)
  exact lt_of_le_of_lt ha.1 (half_lt_self he)
end
end ZilberPink.Coordinates.JointCusp.StripOperator
