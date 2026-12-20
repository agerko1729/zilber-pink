import ZilberPink.CauchySystemTests
import ZilberPink.RiemannCoverInterpolation

/-!
# Smooth compactly supported tests in the ordinary complex plane
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

def plane : PlaneAtlas ℂ where
  proj := id
  cont := continuous_id
  chart _ := ⟨univ,id,continuous_id,fun _ _ => rfl,isOpen_univ,by simp⟩
  mem x := ⟨x,mem_univ _,rfl⟩

abbrev Scalar := tests plane
abbrev D := W plane plus

theorem away {f : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] 0) : Away plane f x := by
  change x ∉ id '' tsupport f
  rw [image_id]
  exact notMem_tsupport_iff_eventuallyEq.mpr h

theorem smooth_iff {f : ℂ → ℂ} : Field plane f ↔ ∀ x, ContDiffAt ℝ ∞ f x := Iff.rfl

theorem D_eq {f g : ℂ → ℂ} {z : ℂ} (he : f =ᶠ[𝓝 z] g) : D f z = D g z := by
  change fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I = fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I
  rw [he.fderiv_eq]

theorem D_zero {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : D f z = 0 := by
  change fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I = 0
  rw [h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
  simp [← mul_assoc]

end CauchySystem
end
end ZilberPink.RiemannCover
