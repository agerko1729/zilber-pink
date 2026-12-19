import ZilberPink.RemarkingTransport
import ZilberPink.FullDomainSingular

/-!
# A path with identity transport preserves the monodromy and generic groups
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

def IdentityTransport (V : Variation M r) (x z : X) :=
  ∃ γ : Path (M.point x) (M.point z), V.transportChange γ = 1

theorem ReferenceLattice.identityTransport (D : V.ReferenceLattice z) (hs : M.Smooth) (x : X) :
    (D.variation hs).IdentityTransport x z := by
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  refine ⟨γ,?_⟩
  rw [D.transportChange,ReferenceLattice.marking,ReferenceLattice.marking,
    referenceTransport_self,mul_one,hγ,mul_inv_cancel]

variable (h : V.IdentityTransport x z)
omit [IrreducibleSpace X]
include h

theorem IdentityTransport.symm : V.IdentityTransport z x := by
  obtain ⟨γ,hγ⟩ := h
  exact ⟨γ.symm,by rw [transportChange_symm,hγ,inv_one]⟩

theorem IdentityTransport.mono : V.monodromyGroup x ≤ V.monodromyGroup z := by
  obtain ⟨γ,hγ⟩ := h
  rintro _ ⟨δ,rfl⟩
  exact ⟨γ.symm.trans (δ.trans γ),by
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm,hγ,one_mul,inv_one,mul_one]⟩

theorem IdentityTransport.generic_le : V.genericGroup x ⊆ V.genericGroup z := by
  obtain ⟨γ,hγ⟩ := h
  intro T ht
  have he := V.transport_maps_genericGroup γ ht
  rw [hγ] at he
  change (1 : Mat r) * T * 1 ∈ V.genericGroup z at he
  rwa [one_mul,mul_one] at he

theorem IdentityTransport.generic_eq : V.genericGroup x = V.genericGroup z :=
  h.generic_le.antisymm h.symm.generic_le

end
end ZilberPink.Coordinates.Variation
