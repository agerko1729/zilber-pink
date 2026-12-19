import ZilberPink.AANFlat
import ZilberPink.AACCover
import ZilberPink.AACSmooth

/-!
# A finite cover of a Zariski open suffices for flat Lie descent

Use the image on the fundamental group. No normality of
the covering and no rational structure on the target are needed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (M : ProjectiveModel X n) {U : Set X} (π : C(Y, ↥(M.value ⁻¹' U))) (y : Y)

noncomputable def openCoverLoops : FundamentalGroup Y y →* FundamentalGroup M.Points (π y).val :=
  (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(M.value ⁻¹' U), M.Points))
    (π y)).comp (FundamentalGroup.map π y)

theorem finiteIndex_openCoverLoops [IrreducibleSpace X] (hs : M.Smooth) (ho : IsOpen U)
    (hπ : IsCoveringMap π) (hy : (π ⁻¹' {π y}).Finite) : (M.openCoverLoops π y).range.FiniteIndex := by
  let A := FundamentalGroup.map π y
  let B := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(M.value ⁻¹' U), M.Points)) (π y)
  haveI : A.range.FiniteIndex := PathCover.finite_index_of_finite_fiber hπ y hy
  have hB : Function.Surjective B := M.open_fundamental_surjective ho hs (π y)
  have he : (M.openCoverLoops π y).range = A.range.map B := by
    ext a
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨A g,⟨g,rfl⟩,rfl⟩
    rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨g,rfl⟩
  rw [he]
  constructor
  rw [← Subgroup.relIndex_top_right, ← Subgroup.map_top_of_surjective B hB,
    Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
  haveI : (A.range ⊔ B.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  exact Subgroup.FiniteIndex.index_ne_zero

end ZilberPink.Coordinates.ProjectiveModel
