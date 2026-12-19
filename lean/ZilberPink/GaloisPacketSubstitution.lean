import ZilberPink.GaloisPacketMarking

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] (M : Markings W F H D T Γ)
    {E : SubfieldQ}

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (f : Γ →* GalQ) (hi : Injective f) (hf : Continuous f)
    (ha : ∀ a : W, Continuous (fun g => M.α g (M.ι a)))
include hi hf ha

theorem substitution_over_field [FiniteDimensional ℚ E] (he : E.fixingSubgroup ≤ M.kernel.map f) :
    ∃ p : E.fixingSubgroup →* M.kernel, (∀ g, f (p g).val = g.val) ∧
      (M.kernel.subtype.comp p).range.FiniteIndex ∧
      (∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a))) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  have hex (g : E.fixingSubgroup) : ∃ k : M.kernel, f k.val = g.val := by
    obtain ⟨k,hk,hg⟩ := he g.property
    exact ⟨⟨k,hk⟩,hg⟩
  choose v hv using hex
  let p : E.fixingSubgroup →* M.kernel :=
    { toFun := v
      map_one' := by apply Subtype.ext; apply hi; rw [hv,Subgroup.coe_one,Subgroup.coe_one,map_one]
      map_mul' g k := by apply Subtype.ext; apply hi; rw [hv,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,hv,hv] }
  have hs : (M.kernel.subtype.comp p).range = E.fixingSubgroup.comap f := by
    ext g
    constructor
    · rintro ⟨a,rfl⟩
      change f (v a).val ∈ E.fixingSubgroup
      rw [hv]
      exact a.property
    intro h
    exact ⟨⟨f g,h⟩,hi (hv ⟨f g,h⟩)⟩
  have hj : Continuous (fun g => (v g).val) := by
    apply (hf.isClosedEmbedding hi).isEmbedding.isInducing.continuous_iff.mpr
    exact continuous_subtype_val.congr fun g => (hv g).symm
  refine ⟨p,hv,?_,fun a => (ha a).comp hj⟩
  rw [hs]
  haveI := (E.fixingSubgroup.comap f).quotient_finite_of_isOpen (E.fixingSubgroup_isOpen.preimage hf)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Any initial number field may be included, so the arithmetic model and
the marked point can be kept fixed throughout all precisions. -/
theorem exists_packet_substitution [Finite H] (ho : IsOpenMap f) (B : SubfieldQ) [FiniteDimensional ℚ B] :
    ∃ (E : SubfieldQ) (p : E.fixingSubgroup →* M.kernel), FiniteDimensional ℚ E ∧ B ≤ E ∧
      (∀ g, f (p g).val = g.val) ∧ (M.kernel.subtype.comp p).range.FiniteIndex ∧
      (∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a))) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  have hs : IsOpen (M.kernel : Set Γ) := M.isOpen_kernel fun i => (ha _).comp continuous_inv
  obtain ⟨E,hE,he,_⟩ := field_of_open (M.kernel.map f ⊓ B.fixingSubgroup) ((ho _ hs).inter B.fixingSubgroup_isOpen)
  letI := hE
  have h₁ : B ≤ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.le_iff_le,he]
    exact inf_le_right
  have h₂ : E.fixingSubgroup ≤ M.kernel.map f := he.le.trans inf_le_left
  obtain ⟨q,hq⟩ := M.substitution_over_field f hi hf ha h₂
  exact ⟨E,q,hE,h₁,hq⟩

end
end ZilberPink.Trace.Markings
