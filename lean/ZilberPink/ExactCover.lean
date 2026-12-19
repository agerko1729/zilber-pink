import ZilberPink.CuspLatticeCrossing

/-!
# A regular surjection from the complement of a normal crossings boundary
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

/-- A boundary presentation of the base alone. At each point
    the omitted set is exactly the union of the designated walls. -/
def ProjectiveModel.HasExactCrossingCover (M : ProjectiveModel X n) : Prop :=
  ∃ (B : ModelObj) (U : Set B.X) (ho : IsOpen U) (_ : IrreducibleSpace U)
    (f : U → X) (_ : (B.M.restrictOpen ho).RegularInCharts M f),
      B.M.ClassicallyCompact ∧ Surjective f ∧ B.M.ExactCrossing U

theorem ProjectiveModel.HasExactCrossingCover.crossing (h : M.HasExactCrossingCover) :
    M.HasCrossingCover := by
  obtain ⟨B,U,ho,hi,f,hf,hc,hs,he⟩ := h
  exact ⟨B,U,ho,hi,f,hf,hc,hs,he.coordinate⟩

theorem ProjectiveModel.ExactCrossing.hasExactCrossingCover [IrreducibleSpace X]
    {U : Set X} [IrreducibleSpace U] (h : M.ExactCrossing U) (ho : IsOpen U)
    (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    (M.restrictOpen ho).HasExactCrossingCover :=
  ⟨⟨X,n,M,hs⟩,U,ho,inferInstance,id,(M.restrictOpen ho).regular_id,hk,surjective_id,h⟩

theorem Variation.CommonBoundaryCover.exactCrossing {V : Variation M r} (h : V.CommonBoundaryCover) :
    M.HasExactCrossingCover := by
  obtain ⟨B,U,ho,hi,f,hf,hc,hs,he⟩ := h
  exact ⟨B,U,ho,hi,f,hf,hc,hs,he.exactCrossing B.smooth⟩
end
end ZilberPink.Coordinates
