import ZilberPink.JointCuspMarking
import ZilberPink.JointCuspOpposition

/-! # A logarithmic Hodge filtration in several boundary parameters -/

namespace ZilberPink.Coordinates.Variation

open Set Filter JointCusp NormedSpace
open scoped Matrix.Norms.Elementwise Topology

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec k × Vec d → X}

theorem exists_logarithmic_chart (hk : 0 < k)
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → M.AnalyticSource f x) :
    ∃ (b : X) (H F : Vec k × Vec d → Mat r) (m : Fin k → ℕ) (N : Fin k → Mat r),
      (∀ i, 0 < m i) ∧ Logs N ∧ Pencils V.weight V.label (V.Q b) H (fun i => exp (N i)) ∧
      Unwinds V.label H N F ∧
      ∀ x ∈ region k d, ∃ γ : Path (M.point (f (power m (down x.1),x.2))) (M.point b), (V.transportedFrame γ).val = H x := by
  obtain ⟨b,H,m,N,hm,hn,h,hγ⟩ := V.cusp_pencils hf
  obtain ⟨F,hF⟩ := h.exists_unwinds hn hk
  exact ⟨b,H,F,m,N,hm,hn,h,hF,hγ⟩

end ZilberPink.Coordinates.Variation
