import ZilberPink.HodgeCoordinates
import ZilberPink.HodgeIdentification

/-!
# Restricting a normalizing group to the stabilizer of the domain

If an isometry normalizing the generic group identifies two flags
of the connected domain, it stabilizes the domain. Restriction
therefore gives exactly the same quotient of this domain.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)}

/-- Stabilizer of the orbit in rational changes of marking. -/
def domainStabilizer (z : X) : Subgroup (RationalChange r) where
  carrier := {e | ∀ B, e.l * B ∈ frames (V.hodgeDomain z) ↔ B ∈ frames (V.hodgeDomain z)}
  one_mem' := fun _ => by rw [RationalChange.one_l, one_mul]
  mul_mem' {e t} he ht B := by rw [RationalChange.mul_l, mul_assoc, he _, ht _]
  inv_mem' {e} he B := by rw [← he (e⁻¹.l * B), RationalChange.inv_l, ← mul_assoc, e.lv, one_mul]

omit [IrreducibleSpace X] in
theorem preservesDomain_iff : V.PreservesDomain z Γ ↔ Γ ≤ V.domainStabilizer z := by
  refine ⟨fun h e he B => ⟨fun hm => ?_, h e he B⟩, fun h e he B => (h he B).mpr⟩
  simpa only [RationalChange.inv_l, ← mul_assoc, e.vl, one_mul] using h _ (Γ.inv_mem he) _ hm

theorem monodromy_le_domainStabilizer (hs : M.Smooth) (z : X) :
    V.monodromyGroup z ≤ V.domainStabilizer z := by
  apply V.preservesDomain_iff.mp
  rintro _ ⟨γ, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, V.monodromy_maps_hodgeDomain hs _ ⟨γ, rfl⟩ (V.transportChange_isometry γ) hB, rfl⟩

variable (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
include hs hQ hN

theorem mem_domainStabilizer_of_meeting {e : RationalChange r} (he : e ∈ Γ)
    (B C : V.hodgeDomain z) (hf : ∀ p, step V.label C.val.val p = e.l.mulVec '' step V.label B.val.val p) :
    e ∈ V.domainStabilizer z := by
  have hb := V.polarized z z (V.covers z)
  have hm : e.moveFrame (hQ e he) '' V.hodgeDomain z = V.hodgeDomain z :=
    PolarizedQuotient.image_genericDomain_of_meeting (V.rational_genericGroup hs z) hb hQ hN hb he
      B.property C.property hf
  intro A
  constructor
  · rintro ⟨D, hD, heq⟩
    rw [← hm] at hD
    obtain ⟨T, hT, rfl⟩ := hD
    have hh : e.l * T.val = e.l * A := heq
    refine ⟨T, hT, ?_⟩
    simpa only [← mul_assoc, e.vl, one_mul] using congrArg (e.v * ·) hh
  · rintro ⟨T, hT, rfl⟩
    exact ⟨_, hm ▸ mem_image_of_mem _ hT, rfl⟩

theorem exists_stabilizer_identification :
    ∃ E : Identification Γ (V.hodgeDomain z) (Γ ⊓ V.domainStabilizer z) (V.hodgeDomain z), E.ActsBy 1 := by
  have hl := (V.isOpenQuotientMap_hodgeDomain hQ hN hs).isQuotientMap
  have hr := V.isQuotientMap_hodgeDomain (z := z) hs (V.preservesDomain_iff.mpr (inf_le_right (a := Γ)))
  refine ⟨⟨Homeomorph.refl _, ?_, hl, hr⟩, fun _ => (one_mul _).symm⟩
  intro B C
  constructor
  · intro h
    obtain ⟨e, he, hf⟩ := (PolarizedQuotient.mk_eq_iff (Γ ⊓ V.domainStabilizer z) B.val C.val).mp (congrArg Subtype.val h)
    exact Subtype.ext ((PolarizedQuotient.mk_eq_iff Γ _ _).mpr ⟨e, he.1, hf⟩)
  · intro h
    obtain ⟨e, he, hf⟩ := (PolarizedQuotient.mk_eq_iff Γ B.val C.val).mp (congrArg Subtype.val h)
    exact Subtype.ext ((PolarizedQuotient.mk_eq_iff (Γ ⊓ V.domainStabilizer z) B.val C.val).mpr
      ⟨e, ⟨he, V.mem_domainStabilizer_of_meeting hs hQ hN he B C hf⟩, hf⟩)

end ZilberPink.Coordinates.Variation
