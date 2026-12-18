import ZilberPink.CompactPeriodImage
import ZilberPink.FlagStabilizer

/-!
# A holomorphic slice lift through a prescribed frame
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

/-- The lift can be centered at any representative of the central class. -/
theorem exists_centered_slice_plot
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (C : polarizedFrames V.weight V.label (V.Q z)) {f : Vec d → X} (hf : M.Plot f)
    (hc : V.polarizedPeriodMap hΓ (M.point (f 0)) = PolarizedQuotient.mk Γ C) :
    ∃ F : Vec d → Mat r, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧ ∀ᶠ t in 𝓝 0,
      F t ∈ slicePreimage Γ C univ {V.polarizedPeriodMap hΓ (M.point (f t))} := by
  obtain ⟨B, hB, he⟩ := V.polarizedPeriodMap_plot_lift hΓ hf
  obtain ⟨D, hd, heq⟩ := he.self_of_nhds
  obtain ⟨L, hl, hm⟩ := exists_linear_move hQ (heq.trans hc)
  let G := L ∘ B
  have h₀ : G 0 = C.val := (congrArg L hd.symm).trans hl
  have hg : AnalyticAt ℂ G 0 := (L.analyticAt _).comp hB
  have ht : Tendsto G (𝓝 0) (𝓝 C.val) := by simpa only [h₀] using hg.continuousAt.tendsto
  let F := LowerGauge.sliceCoordinates V.label C.val ∘ G
  refine ⟨F, (LowerGauge.analytic_sliceCoordinates _ C.property.1).comp_of_eq hg h₀,
    by simp only [F, Function.comp_apply, h₀, LowerGauge.sliceCoordinates_self _ C.property.1], ?_⟩
  filter_upwards [he, ht.eventually (LowerGauge.eventually_sliceCoordinates V.label C.property.1)] with t he hn
  obtain ⟨P, hP, hp⟩ := he
  obtain ⟨T, hT, hs⟩ := hm P
  have hh : T.val = G t := hT.trans (congrArg L hP)
  refine mem_slicePreimage_of_transport hQ (B := T) (mem_singleton_iff.mpr (hs.trans hp)) Γ.one_mem
    hn.1 hn.2.1 (fun p => ?_)
  rw [one_step_image, hh]
  exact hn.2.2 p

end ZilberPink.Coordinates.Variation
