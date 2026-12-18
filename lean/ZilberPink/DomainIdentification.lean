import ZilberPink.DomainFunctions

/-!
# Comparing two presentations of the same domain quotient

The ambient polarizations may differ. Saturation and closedness
of the frames suffice for the quotient topology even when some
elements act only on the domain. An identification of frames
respecting the equivalence relations descends to a homeomorphism.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Topology Set Function

variable {r : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {Γ Γ' : Subgroup (RationalChange r)}
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}

theorem isQuotientMap_of_closed (hD : IsClosed D)
    (hs : PolarizedQuotient.mk Γ ⁻¹' (PolarizedQuotient.mk Γ '' D) ⊆ D) :
    IsQuotientMap (project (Γ := Γ) (D := D)) := by
  have hm : IsQuotientMap (PolarizedQuotient.mk (w := w) (a := a) (Q := Q) Γ) :=
    isQuotientMap_quotient_mk'
  have hc : Continuous (project (Γ := Γ) (D := D)) :=
    (hm.continuous.comp continuous_subtype_val).subtype_mk _
  refine isQuotientMap_iff_isClosed.mpr ⟨surjective_project, fun U => ⟨fun h => h.preimage hc, ?_⟩⟩
  intro h
  have he : PolarizedQuotient.mk Γ ⁻¹' (Subtype.val '' U) = Subtype.val '' (project ⁻¹' U) := by
    ext B
    constructor
    · rintro ⟨y, hy, he⟩
      let C : D := ⟨B, hs (show PolarizedQuotient.mk Γ B ∈ PolarizedQuotient.mk Γ '' D from he ▸ y.property)⟩
      have hh : project C = y := Subtype.ext he.symm
      exact ⟨C, show project C ∈ U from hh.symm ▸ hy, rfl⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨project C, hC, rfl⟩
  have hu : IsClosed (Subtype.val '' U) :=
    hm.isClosed_preimage.mp (he.symm ▸ hD.isClosedEmbedding_subtypeVal.isClosedMap _ h)
  rw [← preimage_image_eq U Subtype.val_injective]
  exact hu.preimage continuous_subtype_val

/-- A change of frame inducing the same identification of flags. -/
structure Identification (Γ : Subgroup (RationalChange r)) (D : Set (polarizedFrames w a Q))
    (Γ' : Subgroup (RationalChange r)) (D' : Set (polarizedFrames w' a' Q')) where
  frame : D ≃ₜ D'
  eq_class : ∀ B C, project (Γ := Γ') (frame B) = project (frame C) ↔
    project (Γ := Γ) B = project C
  left : IsQuotientMap (project (Γ := Γ) (D := D))
  right : IsQuotientMap (project (Γ := Γ') (D := D'))

namespace Identification

variable (E : Identification Γ D Γ' D')

noncomputable def symm : Identification Γ' D' Γ D where
  frame := E.frame.symm
  eq_class B C := by simpa using (E.eq_class (E.frame.symm B) (E.frame.symm C)).symm
  left := E.right
  right := E.left

noncomputable def forward (x : DomainQuotient Γ D) : DomainQuotient Γ' D' :=
  project (E.frame (surjective_project x).choose)

theorem forward_project (B : D) : E.forward (project B) = project (E.frame B) :=
  (E.eq_class _ _).mpr (surjective_project (project (Γ := Γ) B)).choose_spec

theorem continuous_forward : Continuous E.forward := by
  apply E.left.continuous_iff.mpr
  simp only [comp_def, forward_project]
  exact E.right.continuous.comp E.frame.continuous

private theorem reverse_forward (x : DomainQuotient Γ D) : E.symm.forward (E.forward x) = x := by
  obtain ⟨B, rfl⟩ := surjective_project x
  rw [forward_project, forward_project]
  exact congrArg project (E.frame.symm_apply_apply B)

/-- The induced map need not extend to a homeomorphism of the
full spaces of polarized flags. -/
noncomputable def homeo : DomainQuotient Γ D ≃ₜ DomainQuotient Γ' D' where
  toFun := E.forward
  invFun := E.symm.forward
  left_inv := E.reverse_forward
  right_inv := E.symm.reverse_forward
  continuous_toFun := E.continuous_forward
  continuous_invFun := E.symm.continuous_forward

@[simp] theorem homeo_project (B : D) : E.homeo (project B) = project (E.frame B) :=
  E.forward_project B

end Identification
end ZilberPink.Coordinates.DomainQuotient
