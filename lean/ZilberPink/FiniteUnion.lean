import ZilberPink.ChosenConclusion

/-!
# Finite unions and maximal members

Finiteness here means that finitely many members cover
the locus. The family itself need not be finite.
-/

namespace ZilberPink

open Set

variable {X : Type*} [TopologicalSpace X]

def FiniteUnion (U : Set (Subvariety X)) : Prop :=
  ∃ F : Set (Subvariety X), F ⊆ U ∧ F.Finite ∧ locus U = locus F

variable {U : Set (Subvariety X)}

theorem FiniteLocus.finiteUnion (h : FiniteLocus U) : FiniteUnion U :=
  ⟨maximalMembers U,fun _ hz => hz.1,h.1,h.2.1⟩

theorem FiniteUnion.finite_maximal (h : FiniteUnion U) : (maximalMembers U).Finite := by
  classical
  obtain ⟨F,hu,hf,he⟩ := h
  let S := (fun Z : Subvariety X => (Z : Set X)) '' F
  have hs : S.Finite := hf.image _
  have hc : ∀ C ∈ hs.toFinset, IsClosed C := by
    intro C hC
    obtain ⟨Z,_,rfl⟩ := hs.mem_toFinset.mp hC
    exact Z.isClosed
  apply hf.subset
  intro Y hY
  have ha : (Y : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
    rw [hs.coe_toFinset]
    intro x hx
    have hz : x ∈ locus U := mem_iUnion₂.mpr ⟨Y,hY.1,hx⟩
    obtain ⟨Z,hZ,hxZ⟩ := mem_iUnion₂.mp (he ▸ hz)
    exact ⟨Z,⟨Z,hZ,rfl⟩,hxZ⟩
  obtain ⟨C,hC,hYC⟩ := isIrreducible_iff_sUnion_isClosed.mp Y.isIrreducible hs.toFinset hc ha
  obtain ⟨Z,hZ,rfl⟩ := hs.mem_toFinset.mp hC
  have hle : Y ≤ Z := hYC
  by_cases heq : Y = Z
  · rwa [heq]
  exact (hY.2 Z (hu hZ) (lt_of_le_of_ne hle heq)).elim

theorem finiteUnion_iff_maximal [IrreducibleSpace X] (hf : Order.height (whole X) < ⊤) :
    FiniteUnion U ↔ (maximalMembers U).Finite :=
  ⟨FiniteUnion.finite_maximal,fun h => (finiteLocus_of_finite_max hf _ h).finiteUnion⟩

end ZilberPink
