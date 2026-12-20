import ZilberPink.BBTExistChange
import ZilberPink.ConjugateGroup

/-!
# The induced holomorphic isomorphism of full flag quotients
-/

namespace ZilberPink.Coordinates.ShiftedChange
open Set Filter DomainQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    (S : ShiftedChange w a Q w' a' Q')
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    {Γ Γ' : Subgroup (RationalChange r)}

theorem move_mul (f : RationalChange r) (B : Mat r) :
    S.move (f.l * B) = (S.e * f * S.e⁻¹).l * S.move B := by
  rw [S.move_apply,S.move_apply,RationalChange.mul_l,RationalChange.mul_l,RationalChange.inv_l]
  change _ = ColumnOrder.reorder S.σ ((S.e.l * f.l * S.e.v) * (S.e.l * B))
  rw [mul_assoc,← mul_assoc S.e.v,S.e.vl,one_mul,mul_assoc]

theorem preserves (hΓ : ∀ f ∈ Γ, S.e * f * S.e⁻¹ ∈ Γ')
    {B C : polarizedFrames w a Q} (h : PolarizedQuotient.mk Γ B = PolarizedQuotient.mk Γ C) :
    PolarizedQuotient.mk Γ' (S.frames B) = PolarizedQuotient.mk Γ' (S.frames C) := by
  obtain ⟨f,hf,he⟩ := (PolarizedQuotient.mk_eq_iff Γ _ _).mp h
  have hh (p : ℤ) : step a C.val p = step a (f.l * B.val) p :=
    (he p).trans (columnSpace_mul ..).symm
  refine (PolarizedQuotient.mk_eq_iff Γ' _ _).mpr ⟨_,hΓ f hf,fun p => ?_⟩
  change step a' (S.move C.val) p = _ '' step a' (S.move B.val) p
  rw [S.steps_eq hh p,S.move_mul]
  exact columnSpace_mul ..

def identification (hD : D = univ) (hD' : D' = univ) (he : S.e.conjugateGroup Γ = Γ') :
    Identification Γ D Γ' D' where
  frame :=
    { toFun := fun B => ⟨S.frames B.val,hD'.symm ▸ mem_univ _⟩
      invFun := fun C => ⟨S.frames.symm C.val,hD.symm ▸ mem_univ _⟩
      left_inv := fun B => Subtype.ext (S.frames.symm_apply_apply B.val)
      right_inv := fun C => Subtype.ext (S.frames.apply_symm_apply C.val)
      continuous_toFun := (S.frames.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (S.frames.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  eq_class := by
    intro B C
    constructor
    · intro h
      have hm (f) (hf : f ∈ Γ') : S.reverse.e * f * S.reverse.e⁻¹ ∈ Γ := by
        rw [← he] at hf
        exact (S.e.mem_conjugateGroup Γ f).mp hf
      have hh := S.reverse.preserves hm (congrArg Subtype.val h)
      change PolarizedQuotient.mk Γ (S.frames.symm (S.frames B.val)) =
        PolarizedQuotient.mk Γ (S.frames.symm (S.frames C.val)) at hh
      rw [S.frames.symm_apply_apply,S.frames.symm_apply_apply] at hh
      exact Subtype.ext hh
    intro h
    have hm (f) (hf : f ∈ Γ) : S.e * f * S.e⁻¹ ∈ Γ' := by rw [← he]; simpa
    exact Subtype.ext (S.preserves hm (congrArg Subtype.val h))
  left := isQuotientMap_of_closed (by rw [hD]; exact isClosed_univ) (by rw [hD]; exact subset_univ _)
  right := isQuotientMap_of_closed (by rw [hD']; exact isClosed_univ) (by rw [hD']; exact subset_univ _)

theorem pullback {E : Identification Γ D Γ' D'}
    (he : ∀ B, (E.frame B).val.val = S.move B.val.val) {x : DomainQuotient Γ D}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ' D' → F}
    (hv : Holomorphic univ (E.homeo x) v) : Holomorphic univ x (v ∘ E.homeo) := by
  obtain ⟨C,hc,g,hg,h⟩ := hv
  obtain ⟨B,rfl⟩ := E.frame.surjective C
  refine ⟨B,E.homeo.injective ((E.homeo_project B).trans hc),g ∘ S.move,
    hg.comp_of_eq (S.move.analyticAt _) (he B).symm,?_⟩
  filter_upwards [(E.frame.continuous.tendsto B).eventually h] with T ht _
  change g (S.move T.val.val) = v (E.homeo (project T))
  rw [← he T,E.homeo_project]
  exact ht (mem_univ _)

end
end ZilberPink.Coordinates.ShiftedChange
