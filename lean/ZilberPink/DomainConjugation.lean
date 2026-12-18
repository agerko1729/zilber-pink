import ZilberPink.ConjugateGroup
import ZilberPink.DomainGerms
import ZilberPink.DomainParameter

/-!
Conjugating the group and changing coordinates on the domain frames
induces an identification of the two domain quotients. The change of
coordinates need only carry the indicated frame sets onto each other.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Topology

variable {r : ℕ} {w w' : ℤ} {a : Fin r → ℤ}
  {Q Q' : Matrix (Fin r) (Fin r) ℚ} {Γ : Subgroup (RationalChange r)}
  {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a Q')}

private theorem exists_frameMap (e : RationalChange r)
    (h : MapsTo (e.l * ·) (frames D) (frames D')) :
    ∃ f : D → D', Continuous f ∧ ∀ B, (f B).val.val = e.l * B.val.val := by
  have hm (B : D) : ∃ C : D', C.val.val = e.l * B.val.val := by
    obtain ⟨C, hC, he⟩ := h ⟨B.val, B.property, rfl⟩
    exact ⟨⟨C, hC⟩, he⟩
  choose f hf using hm
  refine ⟨f, ?_, hf⟩
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun B => (f B).val.val)
  simp only [hf]
  exact continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)

private theorem forward_class (e : RationalChange r) {B C : D} {B' C' : D'}
    (hB : B'.val.val = e.l * B.val.val) (hC : C'.val.val = e.l * C.val.val)
    (h : project (Γ := Γ) B = project C) :
    project (Γ := e.conjugateGroup Γ) B' = project C' := by
  obtain ⟨g, hg, hf⟩ := (PolarizedQuotient.mk_eq_iff Γ B.val C.val).mp (congrArg Subtype.val h)
  apply Subtype.ext
  apply (PolarizedQuotient.mk_eq_iff _ B'.val C'.val).mpr
  refine ⟨e * g * e⁻¹, (e.conj_mem_conjugateGroup Γ g).mpr hg, fun p => ?_⟩
  have hs (T A : Mat r) : step a (T * A) p = T.mulVec '' step a A p :=
    columnSpace_mul _ _ _
  have he : (e * g * e⁻¹).l * e.l = e.l * g.l := by
    rw [← RationalChange.mul_l, inv_mul_cancel_right, RationalChange.mul_l]
  rw [hB, hC, ← hs, ← mul_assoc, he, mul_assoc, hs, hs, hs, hf]

/-- Identification by rational left multiplication. Both quotient topologies
refer only to the domains in the two possibly different polarizations. -/
theorem exists_identification (e : RationalChange r)
    (h : (e.l * ·) '' frames D = frames D')
    (hl : IsQuotientMap (project (Γ := Γ) (D := D)))
    (hr : IsQuotientMap (project (Γ := e.conjugateGroup Γ) (D := D'))) :
    ∃ E : Identification Γ D (e.conjugateGroup Γ) D', E.ActsBy e := by
  obtain ⟨f, cf, hf⟩ := exists_frameMap e (D := D) (D' := D') (by
    intro B hB
    rw [← h]
    exact ⟨B, hB, rfl⟩)
  obtain ⟨g, cg, hg⟩ := exists_frameMap e⁻¹ (D := D') (D' := D) (by
    rw [← h]
    rintro _ ⟨B, hB, rfl⟩
    simpa only [RationalChange.inv_l, ← mul_assoc, e.vl, one_mul] using hB)
  have hgf (B : D) : g (f B) = B := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hg, hf, RationalChange.inv_l, ← mul_assoc, e.vl, one_mul]
  have hfg (C : D') : f (g C) = C := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hf, hg, RationalChange.inv_l, ← mul_assoc, e.lv, one_mul]
  let F : D ≃ₜ D' := ⟨⟨f, g, hgf, hfg⟩, cf, cg⟩
  have he (B C : D) : project (Γ := e.conjugateGroup Γ) (F B) = project (F C) ↔
      project (Γ := Γ) B = project C := by
    refine ⟨fun hp => ?_, forward_class e (hf B) (hf C)⟩
    have hh := forward_class e⁻¹ (hg (f B)) (hg (f C)) hp
    rw [RationalChange.inv_conjugateGroup, hgf, hgf] at hh
    exact hh
  exact ⟨⟨F, he, hl, hr⟩, hf⟩

end ZilberPink.Coordinates.DomainQuotient
