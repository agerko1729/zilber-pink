import ZilberPink.MotionHomeomorph
import ZilberPink.MarkingHomotopy
import ZilberPink.ZVGradient
import ZilberPink.ZVMoveCover

/-!
# Transfer of the controlled motion to a prescribed marking
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut Hermitian

variable {ι F Ω Θ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ]
    (X : FlatCover F Ω) (Y : FlatCover F Θ) {p q : ι → ℂ}

/-- A marking induced by a smooth motion sufficiently close to the identity. -/
def Nearby (p q : ι → ℂ) : Prop :=
  ∃ (φ : MarkedMotion X Y) (g : ℂ ≃ₜ ℂ), EqOn φ.forward.base g X.base ∧
    Differentiable ℝ (g : ℂ → ℂ) ∧ (∀ i, g (p i) = q i) ∧
    ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16

variable {X Y}

theorem Nearby.bound (h : Nearby X Y p q) (hX : X.base = (range p)ᶜ)
    {C : ℝ} (hb : SmallMotion p q C) :
    ∃ φ : MarkedMotion X Y, φ.forward.BeltramiBound C := by
  obtain ⟨φ,g,hφ,hg,he,hd⟩ := h
  obtain ⟨f,hf,hi,hq,hfd⟩ := hb
  have hh : EqOn g f X.baseᶜ := by
    rw [hX,compl_compl]
    rintro _ ⟨i,rfl⟩
    exact (he i).trans (hq i).symm
  obtain ⟨ψ,hψ,_⟩ := φ.marked_base hφ hg hf hi hd (fun z => (hfd z).1) hh
  refine ⟨ψ,fun z _ => ?_⟩
  rw [hψ]
  exact (hfd z).2

theorem nearby_move (X : FlatCover F Ω) (g : ℂ ≃ₜ ℂ)
    (h : ContDiff ℝ 1 (g : ℂ → ℂ)) (hi : ContDiff ℝ 1 (g.symm : ℂ → ℂ))
    (hm : ∀ i, g (p i) = q i)
    (hd : ∀ z, ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16) :
    Nearby X (moveCover X g) p q :=
  ⟨moveMarking X g h hi,g,fun _ _ => rfl,h.differentiable one_ne_zero,hm,hd⟩

end
end ZilberPink.Energy.Motion
