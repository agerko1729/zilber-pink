import ZilberPink.InertiaMeridian

/-!
# Existence of a meridian at any finite place and at infinity
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Energy.Hermitian

theorem exists_meridian {P : Finset ℂ} (z : punctured P) (b : Place) : ∃ a : Loops z, Meridian b a := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (b.avoids P.finite_toSet))
  have hs (w : ℂ) (hw : ‖b.output w‖ ∈ Ioo 0 δ) : w ∈ punctured P := by
    have hv := h (mem_ball_zero_iff.mpr hw.2) (norm_pos_iff.mp hw.1)
    rwa [b.input_output] at hv
  cases b with
  | some p =>
    have he : finiteEnd p δ ⊆ punctured P := hs
    obtain ⟨D,hd⟩ := exists_finiteEndSheets (X := puncturedCover P z) hδ he
    exact ⟨D.a,δ,δ/2,half_pos hδ,half_lt_self hδ,he,hd _ (half_pos hδ) (half_lt_self hδ)⟩
  | none =>
    have hr : 0 < δ⁻¹ := inv_pos.mpr hδ
    have he : infinityEnd δ⁻¹ ⊆ punctured P := by
      intro w hw
      apply hs w
      change ‖w⁻¹‖ ∈ Ioo 0 δ
      rw [norm_inv]
      exact ⟨inv_pos.mpr (hr.trans hw),(inv_lt_comm₀ (hr.trans hw) hδ).mpr hw⟩
    obtain ⟨D,hd⟩ := exists_infinityEndSheets (X := puncturedCover P z) hr he
    exact ⟨D.a,_,δ⁻¹+1,hr,lt_add_one _,he,hd _ (lt_add_one _)⟩

end
end ZilberPink.RiemannCover.Inertia
