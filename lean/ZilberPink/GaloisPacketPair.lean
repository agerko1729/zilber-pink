import ZilberPink.GaloisPacketMass
import ZilberPink.GaloisPacketMarking

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

namespace PacketField

variable {M p x m} (A : M.PacketField p x m) {L : SubfieldQ} (h : A.K ≤ L)

theorem level_iff (g k : E.fixingSubgroup) :
    embedding L k.val ∈ packet h g.val ↔ M.level m (p k • x) = M.level m (p g • x) :=
  A.embedding_iff k g

variable [FiniteDimensional ℚ L]

theorem lifts (g : E.fixingSubgroup) (σ : L →+* ℂ) :
    σ ∈ packet h g.val ↔ ∃ k : E.fixingSubgroup,
      embedding L k.val = σ ∧ M.level m (p k • x) = M.level m (p g • x) := by
  constructor
  · intro hσ
    obtain ⟨k,rfl⟩ := embedding_surjective L σ
    have hk := (mem_packet_iff _ _ _).mp (packet_restrict h g.val A.base g.property hσ)
    rw [inv_one,one_mul] at hk
    exact ⟨⟨k,hk⟩,rfl,(A.level_iff h g ⟨k,hk⟩).mp hσ⟩
  rintro ⟨k,rfl,hk⟩
  exact (A.level_iff h g k).mpr hk

theorem weight (g : GalQ) :
    mass (packet h g) = 1 / ((finrank ℚ E : ℝ) * (M.stabilizer p x m).index) := by
  rw [mass_packet,A.degree,Nat.cast_mul]

/-- Distinct level systems have disjoint packets of equal mass. Each packet consists
of all extensions to the ambient data field, and lies over the specified embedding of E. -/
theorem two_packets (g : E.fixingSubgroup) (hg : M.level m (p g • x) ≠ M.level m x) :
    Disjoint (packet h 1) (packet h g.val) ∧
      packet h 1 ⊆ packet (A.base.trans h) 1 ∧ packet h g.val ⊆ packet (A.base.trans h) 1 ∧
      mass (packet h 1) = 1 / ((finrank ℚ E : ℝ) * (M.stabilizer p x m).index) ∧
      mass (packet h g.val) = mass (packet h 1) := by
  refine ⟨Set.disjoint_left.mpr fun σ hσ ht => ?_,packet_restrict h 1 A.base E.fixingSubgroup.one_mem,
    packet_restrict h g.val A.base g.property,A.weight h 1,(A.weight h g.val).trans (A.weight h 1).symm⟩
  have he := (A.embedding_iff g 1).mp (ht.symm.trans hσ)
  exact hg (by simpa only [map_one,one_smul] using he)

end PacketField
end
end ZilberPink.Trace.Markings
