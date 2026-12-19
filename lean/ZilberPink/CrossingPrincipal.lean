import ZilberPink.CrossingClassSelection
import ZilberPink.ABPTensor

/-!
# Algebraicity for locally principal tensor and transported loci

No compactification or restriction on period dimension is
required here. Local principality means one holomorphic
equation on each plot, with no uniform degree bound.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor Twist

variable {X : Type} [TopologicalSpace X] {n r m k d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.SmoothOfDim d) {i x : X} {v : Word r m k → ℂ}

include hs

theorem diskTest_orbitLocus (hx : x ∈ V.patch i) (hv : IntegralVec v)
    (hb : Balanced V.weight V.label (V.H i x) v) : M.DiskTest (V.orbitLocus i v) := by
  obtain ⟨K,hK⟩ := exists_nat_ge
    (pairing (liftRep m k V.weight (V.Q i)) (proj m k V.weight v) (proj m k V.weight v)).re
  rw [V.orbitLocus_eq_image hv (supported_of_balanced (V.polarized i x hx).basis hb) hK]
  exact (V.tensorVariation m k).diskTest_selection rfl hs _ (V.step_selected)

theorem isClosed_orbitLocus_of_principal (hx : x ∈ V.patch i) (hv : IntegralVec v)
    (hb : Balanced V.weight V.label (V.H i x) v) (h : M.PlotPrincipal (V.orbitLocus i v)) :
    IsClosed (V.orbitLocus i v) :=
  h.isClosed (ProjectiveModel.PlotAnalyticSet.isClosed_points h.analytic hs) (V.diskTest_orbitLocus hs hx hv hb)

theorem diskTest_transported (hx : x ∈ V.patch i) : M.DiskTest (V.transported i (V.markedGroup i x)) := by
  obtain ⟨D⟩ := exists_lineDetector (V.markedGroup_rational hx)
  rw [V.transported_eq_orbitLocus hx D]
  exact V.diskTest_orbitLocus hs hx D.integral (V.balanced_detector hx D)

theorem isClosed_transported_of_principal (hx : x ∈ V.patch i)
    (h : M.PlotPrincipal (V.transported i (V.markedGroup i x))) :
    IsClosed (V.transported i (V.markedGroup i x)) :=
  h.isClosed (ProjectiveModel.PlotAnalyticSet.isClosed_points h.analytic hs) (V.diskTest_transported hs hx)

end ZilberPink.Coordinates.Variation
