import ZilberPink.ComparisonMovingQuotient
import ZilberPink.ComparisonImagesLocal
import ZilberPink.ComparisonLatticeBases
import ZilberPink.PeriodFactorJoint

/-!
# Hodge quotients transported to one reference

Take a quotient at a largest joint group. Its intertwining
identity holds for the two splittings brought along any common
path to that marking.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

theorem LocalHodgeQuotient.pointwise (h : V.LocalHodgeQuotient W) (z : X) :
    ∃ P : MTQuotient r s, P.Compatible V.weight V.label (V.H z z) W.label (W.H z z) := by
  obtain ⟨i,j,P,hP⟩ := h.2 z
  obtain ⟨hi,hj,he⟩ := hP.self
  have hv := (V.near_chartQuotient_transition hi (V.covers z)).self.2.2
  have hw := (W.near_chartQuotient_transition (W.covers z) hj).self.2.2
  rw [← h.1] at hw
  exact ⟨_,hw.comp (he.comp hv)⟩

variable [IrreducibleSpace X]

theorem LocalHodgeQuotient.transported (h : V.LocalHodgeQuotient W) (hs : M.Smooth) :
    ∃ (z : X) (P : MTQuotient r s), ∀ (x : X) (γ : Path (M.point x) (M.point z)),
      P.Compatible V.weight V.label (V.transportedFrame γ).val W.label (W.transportedFrame γ).val := by
  obtain ⟨z,_,hm⟩ := ((V.directSum W h.1).group_isGreatest (whole X)).1
  obtain ⟨P,hP⟩ := h.pointwise z
  refine ⟨z,P,fun x γ t ht => ?_⟩
  have hu := V.joint_transported_torus W h.1 γ ht
  rw [(V.directSum W h.1).genericGroup_eq_of_max hs hm] at hu
  have he := hP.intertwines_joint_group (V.polarized _ _ (V.covers z)).basis (W.polarized _ _ (W.covers z)).basis hu
  rwa [← h.1] at he

theorem LocalHodgeQuotient.joint_max (h : V.LocalHodgeQuotient W) (hs : M.Smooth) (Z : Subvariety X) :
    ∃ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z ∧ W.dimPointLie x = W.data.g Z := by
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  obtain ⟨i,j,P,hP⟩ := h.2 x
  have he : M.Near x (V.LinearLieImage W i j P.l) := hP.mono fun y hy => by
    obtain ⟨hi,hj,hl,_⟩ := hy.projection h.1
    exact ⟨hi,hj,hl⟩
  obtain ⟨y,hy,_,_,hv,hw⟩ := exists_joint_max_of_linear_image hs hx he he
  exact ⟨y,hy,hv,hw⟩

end
end ZilberPink.Coordinates.Variation
