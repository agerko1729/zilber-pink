import ZilberPink.GOCoordinates
import ZilberPink.SPCone

/-!
# Locally closed submodels in the original projective coordinates
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
  {U A : Set X} (hu : IsOpen U) (ha : IsClosed A)

def onOpenClosed : ProjectiveModel ↥(U ∩ A) n where
  rep := M.rep ∘ Subtype.val
  nonzero x := M.nonzero x.val
  injective x y c hc he := Subtype.ext (M.injective _ _ c hc he)
  locallyClosed := by
    obtain ⟨C,D,hc,hd,hCD⟩ := M.locallyClosed
    obtain ⟨E,he,hE⟩ := (M.closed_iff Uᶜ).mp hu.isClosed_compl
    obtain ⟨F,hf,hF⟩ := (M.closed_iff A).mp ha
    refine ⟨C ∩ F,D ∪ E,hc.inter hf,hd.union he,fun v hv => ?_⟩
    constructor
    · rintro ⟨⟨hvC,hvF⟩,hvD⟩
      obtain ⟨x,c,hne,rfl⟩ := (hCD v hv).mp ⟨hvC,fun h => hvD (.inl h)⟩
      have hx : x ∈ U := by
        by_contra hn
        exact hvD (.inr (he.2 _ (hE.subset hn) _ hne))
      exact ⟨⟨x,hx,hF.symm.subset ((hf.nonzero_smul_iff _ hne).mp hvF)⟩,c,hne,rfl⟩
    rintro ⟨x,c,hne,rfl⟩
    obtain ⟨h₁,h₂⟩ := (hCD _ hv).mpr ⟨x.val,c,hne,rfl⟩
    refine ⟨⟨h₁,hf.2 _ (hF.subset x.property.2) _ hne⟩,fun h => ?_⟩
    exact hE.symm.subset ((he.nonzero_smul_iff _ hne).mp (h.resolve_left h₂)) x.property.1
  closed_iff S := by
    constructor
    · intro hs
      obtain ⟨B,hb,he⟩ := IsInducing.subtypeVal.isClosed_iff.mp hs
      obtain ⟨C,hc,rfl⟩ := (M.closed_iff B).mp hb
      exact ⟨C,hc,he.symm⟩
    rintro ⟨C,hc,rfl⟩
    exact ((M.closed_iff _).mpr ⟨C,hc,rfl⟩).preimage continuous_subtype_val

theorem sameCoordinates_onOpenClosed : (M.onOpenClosed hu ha).SameCoordinates M Subtype.val :=
  fun _ => ⟨1,one_ne_zero,(one_smul _ _).symm⟩

end ZilberPink.Coordinates.ProjectiveModel
