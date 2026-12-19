import ZilberPink.LegendreCrossing
import ZilberPink.LegendrePeriod
import ZilberPink.IsometricTransport

/-!
# The change of frame along a crossing path
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

open AffineLine

def Patch.travel (i : Patch) : Mat 2 :=
  ((Patch.sheet (-unit) i)⁻¹ * Patch.sheet unit i : Patch.G).val.map (Int.castRingHom ℂ)

theorem shifted_travel (d : Place) (c : ℂ) (h₀ : c ∈ triple) (h₁ : c+1 ∈ triple)
    (hu : (shifted triple c h₀ h₁).sheet above = .middle)
    (hv : (shifted triple c h₀ h₁).sheet below = .middle) :
    ((shifted triple c h₀ h₁).variation.transportChange (crosses d)).l =
      ((shifted triple c h₀ h₁).sheet (site d)).travel := by
  let A := shifted triple c h₀ h₁
  have h := crosses_patch d c h₀ h₁
  have hx := h 0
  have hy := h 1
  rw [Path.source] at hx
  rw [Path.target] at hy
  rw [A.variation.transportChange_in _ h hx hy]
  change ((Patch.transition (A.sheet below) (A.sheet (site d)) (A.f below) : Patch.ZMat).map _ *
    (Patch.transition (A.sheet (site d)) (A.sheet above) (A.f above) : Patch.ZMat).map _) = _
  have hm : Patch.shift (A.f above) = unit := by
    change Patch.shift (1+Complex.I-c) = _
    simp [Patch.shift,real_of_triple h₀]
  have hn : Patch.shift (A.f below) = -unit := by
    change Patch.shift (1-Complex.I-c) = _
    simp [Patch.shift,real_of_triple h₀]
  rw [hu,hv,Patch.transition,Patch.transition,hm,hn,
    show Patch.sheet unit .middle = 1 from rfl,show Patch.sheet (-unit) .middle = 1 from rfl,
    one_mul,inv_one,mul_one,← Matrix.map_mul,← Matrix.SpecialLinearGroup.coe_mul]
  rfl

theorem first_travel (d : Place) :
    (first.variation.transportChange (crosses d)).l = (Patch.pick (d.1:ℂ)).travel := by
  have h := shifted_travel d 0 (by simp [triple]) (by simp [triple])
    (by change Patch.pick (1+Complex.I-0) = _; simp [Patch.pick])
    (by change Patch.pick (1-Complex.I-0) = _; simp [Patch.pick])
  change _ = (Patch.pick ((d.1:ℂ)-0)).travel at h
  rw [sub_zero] at h
  exact h

theorem second_travel (d : Place) :
    (second.variation.transportChange (crosses d)).l = (Patch.pick ((d.1:ℂ)-1)).travel :=
  shifted_travel d 1 (by simp [triple]) (by norm_num [triple])
    (by change Patch.pick (1+Complex.I-1) = _; simp [Patch.pick])
    (by change Patch.pick (1-Complex.I-1) = _; simp [Patch.pick])
end
end ZilberPink.Legendre
