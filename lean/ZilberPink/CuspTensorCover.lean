import ZilberPink.CuspTensorCommon
import ZilberPink.CuspEquationsCover

/-! # Closed tensor orbits from the face weights of the original variation -/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem CommonBoundary.tensor {U : Set X} {ho : IsOpen U} [IrreducibleSpace U]
    {V : Variation (M.restrictOpen ho) r} (h : V.CommonBoundary) (p q : ℕ) :
    (V.tensorVariation p q).CommonBoundary := by
  intro x hx
  obtain ⟨A,P,hP⟩ := h x hx
  obtain ⟨R,hR⟩ := P.common_tensor A.positive hP p q
  exact ⟨A,R,hR⟩

theorem CommonBoundaryCover.tensor {V : Variation M r} (hc : V.CommonBoundaryCover) (p q : ℕ) :
    (V.tensorVariation p q).CommonBoundaryCover := by
  obtain ⟨B,U,ho,hU,f,hf,hk,hd,hb⟩ := hc
  exact ⟨B,U,ho,hU,f,hf,hk,hd,hb.tensor p q⟩

variable [IrreducibleSpace X] (V : Variation M r) (hs : M.Smooth) (hc : V.CommonBoundaryCover)

include hs hc

theorem closedTensorOrbits_of_commonBoundary_cover : V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_commonBoundary_covers hs hc.tensor

theorem closedTransported_of_commonBoundary_cover : V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_commonBoundary_cover hs hc)

end ZilberPink.Coordinates.Variation
