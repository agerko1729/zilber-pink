import ZilberPink.GaloisPacketField
import ZilberPink.YACompatible

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

/-- A number field encoding the stabilizer of the complete reduced pointed system. -/
structure PacketField where
  K : SubfieldQ
  [finite : FiniteDimensional ℚ K]
  base : E ≤ K
  fixing : K.fixingSubgroup = (M.stabilizer p x m).map E.fixingSubgroup.subtype
  degree : finrank ℚ K = finrank ℚ E * (M.stabilizer p x m).index

attribute [instance] PacketField.finite

theorem exists_packetField [FiniteDimensional ℚ E] [Finite H]
    (ha : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a))) :
    Nonempty (M.PacketField p x m) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let S := M.stabilizer p x m
  have hs : IsOpen (S : Set E.fixingSubgroup) := M.isOpen_stabilizer p x m (by
    intro a
    have h := (ha a).comp continuous_inv
    exact h.congr (by intro g; dsimp [subst]; rw [map_inv]; rfl))
  obtain ⟨K,hK,he,hd⟩ := field_of_open (S.map E.fixingSubgroup.subtype)
    (E.fixingSubgroup_isOpen.isOpenMap_subtype_val _ hs)
  letI := hK
  have hb : E ≤ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,IntermediateField.le_iff_le,he]
    exact fun _ ⟨a,_,ha⟩ => ha ▸ a.property
  refine ⟨⟨K,hb,he,?_⟩⟩
  rw [hd,Subgroup.index_map_subtype,E.finrank_eq_fixingSubgroup_index,mul_comm]

namespace PacketField
variable {M p x m} (A : M.PacketField p x m)

theorem mem_iff (g : E.fixingSubgroup) :
    g.val ∈ A.K.fixingSubgroup ↔ g ∈ M.stabilizer p x m := by
  rw [A.fixing]
  exact ⟨fun ⟨k,hk,he⟩ => Subtype.ext he ▸ hk,fun h => ⟨g,h,rfl⟩⟩

theorem embedding_iff (g k : E.fixingSubgroup) :
    embedding A.K g.val = embedding A.K k.val ↔ M.level m (p g • x) = M.level m (p k • x) := by
  rw [embedding_eq_iff]
  change (g⁻¹*k).val ∈ A.K.fixingSubgroup ↔ _
  rw [A.mem_iff,← QuotientGroup.eq,M.quotient_eq_iff,← agree_iff,← M.level_eq_iff]

end PacketField
end
end ZilberPink.Trace.Markings
