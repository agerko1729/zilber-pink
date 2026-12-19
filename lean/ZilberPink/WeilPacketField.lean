import ZilberPink.WeilPacketStabilizer
import ZilberPink.GaloisPacketMass

/-!
# The number field of a reduced character

Its complex embeddings above the marked embedding of the
base field correspond exactly to the distinct translated
trace functions at this precision.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set RiemannCover GaloisPacket IntermediateField
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (f : Γ →* GalQ) (m : ℕ)

structure TraceField where
  E : SubfieldQ
  K : SubfieldQ
  [baseFinite : FiniteDimensional ℚ E]
  [finite : FiniteDimensional ℚ K]
  le : E ≤ K
  base : E.fixingSubgroup = f.range
  fix : K.fixingSubgroup = (stabilizer ρ α m).map f
  faithful : Injective f

attribute [instance] TraceField.finite TraceField.baseFinite

theorem exists_traceField [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hi : Injective f) (ho : IsOpenMap f)
    (hc : ∀ g, Continuous (α g)) (hα : ∀ y, Continuous (fun g => α g y))
    {S : Set G} (hg : Submonoid.closure S = ⊤) (hS : S.Finite) : Nonempty (TraceField ρ α f m) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  obtain ⟨E,hE,he,_⟩ := field_of_open f.range ho.isOpen_range
  obtain ⟨K,hK,hk,_⟩ := field_of_open ((stabilizer ρ α m).map f) (ho _ (isOpen_stabilizer ρ α m hc hα hg hS))
  letI := hE
  letI := hK
  have hle : E ≤ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K,IntermediateField.le_iff_le,he,hk]
    exact fun _ ⟨g,_,heq⟩ => ⟨g,heq⟩
  exact ⟨⟨E,K,hle,he,hk,hi⟩⟩

namespace TraceField

variable {ρ α f m} (A : TraceField ρ α f m)

theorem base_mem (g : Γ) : embedding A.K (f g) ∈ packet A.le 1 := by
  rw [mem_packet_iff,inv_one,one_mul,A.base]
  exact ⟨g,rfl⟩

theorem embedding_eq (g k : Γ) :
    embedding A.K (f g) = embedding A.K (f k) ↔ translated ρ α m g = translated ρ α m k := by
  rw [embedding_eq_iff,← map_inv,← map_mul,A.fix,translated_eq_iff]
  exact ⟨fun ⟨_,h,he⟩ => A.faithful he ▸ h,fun h => ⟨_,h,rfl⟩⟩

theorem exists_lift (σ : packet A.le 1) : ∃ g, embedding A.K (f g) = σ.val := by
  obtain ⟨k,hk⟩ := embedding_surjective A.K σ.val
  have hh := σ.property
  rw [← hk,mem_packet_iff,inv_one,one_mul,A.base] at hh
  obtain ⟨g,rfl⟩ := hh
  exact ⟨g,hk⟩

def reading (σ : packet A.le 1) : reducedConjugates ρ α m :=
  ⟨translated ρ α m (A.exists_lift σ).choose,range_translated ρ α m ▸ mem_range_self _⟩

theorem reading_eq (σ : packet A.le 1) {g : Γ} (hg : embedding A.K (f g) = σ.val) :
    (A.reading σ).val = translated ρ α m g :=
  (A.embedding_eq _ _).mp ((A.exists_lift σ).choose_spec.trans hg.symm)

theorem bijective_reading : Bijective A.reading := by
  constructor
  · intro σ τ he
    apply Subtype.ext
    exact (A.exists_lift σ).choose_spec.symm.trans
      (((A.embedding_eq _ _).mpr (congrArg Subtype.val he)).trans (A.exists_lift τ).choose_spec)
  rintro ⟨u,hu⟩
  rw [← range_translated] at hu
  obtain ⟨g,rfl⟩ := hu
  exact ⟨⟨_,A.base_mem g⟩,Subtype.ext (A.reading_eq _ rfl)⟩

def equivalence : packet A.le 1 ≃ reducedConjugates ρ α m := Equiv.ofBijective A.reading A.bijective_reading

theorem ncard : (packet A.le 1).ncard = (reducedConjugates ρ α m).ncard := Nat.card_congr A.equivalence

theorem degree : Module.finrank ℚ A.K = Module.finrank ℚ A.E * (reducedConjugates ρ α m).ncard := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  rw [← A.ncard,ncard_packet,A.E.finrank_eq_fixingSubgroup_index,A.K.finrank_eq_fixingSubgroup_index,
    mul_comm,Subgroup.relIndex_mul_index (fixingSubgroup_le A.le)]

end TraceField
end
end ZilberPink.Trace.ShortWords
