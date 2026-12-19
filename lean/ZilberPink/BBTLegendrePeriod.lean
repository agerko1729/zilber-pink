import ZilberPink.BBTLegendreClasses
import ZilberPink.BBTLegendreLevel

/-!
# Marking-independent j-value of the Legendre period map
-/

namespace ZilberPink.Legendre.Parameter

open Coordinates UpperCharts
open Modular (level frameJ polarizedJ)
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (A : Parameter M)

theorem frameJ_transport {x z : X} (γ : Path (M.point x) (M.point z)) :
    frameJ (A.variation.transportedFrame γ).val = jInvariant (A.f x) := by
  let V := A.variation
  have he : V.transportChange γ ∈ level := ⟨V.transportChange_integral γ,V.transportChange_isometry γ⟩
  change frameJ ((V.transportChange γ).l * V.H x x) = _
  rw [Modular.frameJ_mul he (V.polarized x x (V.covers x)).mem_polarizedFrames]
  change frameJ (splitting ((A.sheet x).value (A.f x))) = _
  rw [frameJ,splitting,slope_frame]
  exact Delta.J_patch _ (A.charts.covers x)

theorem period_jInvariant [IrreducibleSpace X] (hs : M.Smooth) (z x : X) :
    polarizedJ (A.variation.hodgePeriodMap (A.charts.monodromy_le_level z) hs (M.point x)).val =
      jInvariant (A.f x) := by
  letI := M.pathConnected_points
  exact A.frameJ_transport (PathConnectedSpace.somePath (M.point x) (M.point z))

end
end ZilberPink.Legendre.Parameter
