import ZilberPink.CuspLatticePencil
import ZilberPink.CuspLatticeCrossing
import ZilberPink.RemarkingTransport
import ZilberPink.GOTransport

/-! # Changing an integral presentation preserves the boundary hypothesis -/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open Matrix

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {x y z : X} (D : V.ReferenceLattice z) (hs : M.Smooth)

theorem transportedFrame_at (γ : Path (M.point x) (M.point y)) :
    ((D.variation hs).transportedFrame γ).val = (D.marking y).l * (V.transportedFrame γ).val := by
  change ((D.variation hs).transportChange γ).l * ((D.marking x).l * V.H x x) =
    (D.marking y).l * ((V.transportChange γ).l * V.H x x)
  rw [D.transportChange hs,← mul_assoc,← RationalChange.mul_l,inv_mul_cancel_right,RationalChange.mul_l,mul_assoc]

theorem commonBoundaryCover (hc : V.CommonBoundaryCover) : (D.variation hs).CommonBoundaryCover := by
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc
  refine ⟨B,U,ho,hU,f,hf,hk,hd,?_⟩
  intro x hx
  obtain ⟨A,P,hP⟩ := hb x hx
  refine ⟨A,?_⟩
  let e := D.marking (f P.center)
  apply P.common_change (W := (D.variation hs).pullback hf) A.positive hP e rfl
  · intro y γ
    rw [pullback_transportedFrame,pullback_transportedFrame]
    exact D.transportedFrame_at hs (hf.onPath γ)
  intro γ
  rw [pullback_transportChange,pullback_transportChange,D.transportChange hs]
  rfl

end ZilberPink.Coordinates.Variation.ReferenceLattice
