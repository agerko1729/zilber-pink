import ZilberPink.GenericDomain
import ZilberPink.HodgeQuotient
import ZilberPink.HodgeDomainRegular
import ZilberPink.DomainIdentification

/-!
# Intrinsic parameters on the generic domain

The number of parameters is the domain dimension used in the
defect. Relative holomorphic germs can be tested on a lift in
these coordinates, even in the presence of finite stabilizers.
-/

namespace ZilberPink.Coordinates.Variation

open Topology Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)}

omit [IrreducibleSpace X] in
theorem hodgeDomain_flagInvariant (z : X) : FlagInvariant (V.hodgeDomain z) := by
  rintro _ ⟨C, hC, rfl⟩ B hd he
  obtain ⟨_, H, hH, hp⟩ := C.property
  have hb : B ∈ polarizedFrames V.weight V.label (V.Q z) := ⟨hd, H, hH, fun p => (he p).trans (hp p)⟩
  exact ⟨⟨B, hb⟩, mem_orbitFrames_of_step_eq hd he hC, rfl⟩

theorem exists_hodgeParameter (hs : M.Smooth) (C : V.hodgeDomain z) :
    Nonempty (Parameter C (V.data.a (whole X)).toNat) :=
  exists_parameter C (V.hodgeDomain_flagInvariant z) (V.hodgeDomain_regular hs z C)

theorem holomorphic_iff_hodgeParameter (hs : M.Smooth)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    {C : V.hodgeDomain z} (L : Parameter C (V.data.a (whole X)).toNat)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Set (DomainQuotient Γ (V.hodgeDomain z))) (v : DomainQuotient Γ (V.hodgeDomain z) → F) :
    Holomorphic A (project C) v ↔ ∃ g : DomainQuotient Γ (V.hodgeDomain z) → F,
      AnalyticAt ℂ (g ∘ L.toQuotient Γ) 0 ∧ ∀ᶠ y in 𝓝 (project C), y ∈ A → g y = v y :=
  L.holomorphic_iff_parameter hQ (V.hodgeDomain_locallySaturated hQ hN hs) hI A v

/-- A subgroup acting on the domain need not act on the full
space of frames polarized by the original form. -/
def PreservesDomain (z : X) (Γ : Subgroup (RationalChange r)) : Prop :=
  ∀ e ∈ Γ, ∀ B ∈ frames (V.hodgeDomain z), e.l * B ∈ frames (V.hodgeDomain z)

theorem isQuotientMap_hodgeDomain (hs : M.Smooth) (hd : V.PreservesDomain z Γ) :
    IsQuotientMap (project (Γ := Γ) (D := V.hodgeDomain z)) := by
  have hc := (V.rational_genericGroup hs z).isClosed_genericDomain
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  apply isQuotientMap_of_closed hc
  rintro B ⟨C, hC, he⟩
  obtain ⟨e, hΓ, hf⟩ := (PolarizedQuotient.mk_eq_iff Γ C B).mp he
  obtain ⟨T, hT, he⟩ := V.hodgeDomain_flagInvariant z _ (hd e hΓ _ ⟨C, hC, rfl⟩) B.val
    B.property.1 (fun p => (hf p).trans (columnSpace_mul ..).symm)
  exact (Subtype.ext he : T = B) ▸ hT

end ZilberPink.Coordinates.Variation
