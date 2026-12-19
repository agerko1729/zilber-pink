import ZilberPink.PeriodIdentityPath

/-!
# Transport with the identity matrix preserves the connected period domain
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

variable (h : V.IdentityTransport x z) (hs : M.Smooth)
include h hs

theorem IdentityTransport.orbit :
    orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x) =
    orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z) := by
  rw [h.generic_eq]
  obtain ⟨γ,hγ⟩ := h
  apply (V.rational_genericGroup hs z).orbitFrames_eq_of_mem_real (V.polarized z z (V.covers z)).basis
  have he := V.transportedFrame_mem_hodgeDomain hs γ
  change (V.transportChange γ).l * V.H x x ∈ orbitFrames _ _ _ at he
  rwa [hγ,RationalChange.one_l,one_mul] at he

omit h in
theorem ReferenceLattice.domain_constant (D : V.ReferenceLattice z) (x : X) :
    (D.variation hs).hodgeDomain x = (D.variation hs).hodgeDomain z := by
  unfold hodgeDomain genericDomain
  rw [(D.identityTransport hs x).orbit hs]
  rfl

omit h in
theorem ReferenceLattice.level_constant (D : V.ReferenceLattice z) (x : X) :
    (D.variation hs).DomainLevel hs x Γ ↔ (D.variation hs).DomainLevel hs z Γ := by
  let W := D.variation hs
  have hi : W.integralGenericGroup hs x = W.integralGenericGroup hs z := by
    ext t
    rw [mem_integralGenericGroup,mem_integralGenericGroup,(D.identityTransport hs x).generic_eq]
  unfold DomainLevel PreservesDomain
  rw [hi,D.domain_constant hs x]
  rfl

end
end ZilberPink.Coordinates.Variation
