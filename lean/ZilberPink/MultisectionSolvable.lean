import ZilberPink.MultisectionIdeal
import ZilberPink.MultisectionHodge

/-!
# A topological sufficient condition on a dominant map

A virtually solvable kernel has finite image in every
polarized integral variation on the smooth source.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function

variable {A B : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

theorem finite_on_virtually_solvable_normal (K : Subgroup (A.M.Loops z)) [K.Normal]
    (L : Subgroup K) [L.FiniteIndex] [IsSolvable L] :
    (V.piMatrices (A.M.point z) '' (K : Set (A.M.Loops z))).Finite := by
  let ρ := (V.loopChange z).comp K.subtype
  let Γ := K.map (V.loopChange z)
  have he : (⊤ : Subgroup K).map ρ = Γ := by
    rw [← Subgroup.map_map,show (⊤ : Subgroup K).map K.subtype = K by ext; simp]
  have hr : (L.map ρ).relIndex Γ ≠ 0 := by
    rw [← he,Subgroup.relIndex_map_map,top_sup_eq,Subgroup.relIndex_top_right]
    haveI : (L ⊔ ρ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    exact Subgroup.FiniteIndex.index_ne_zero
  have hl : L.map ρ ≤ Γ := by rw [← he]; exact Subgroup.map_mono le_top
  have hf : (Γ : Set (RationalChange r)).Finite := by
    apply finite_of_perfect_solvable_image (ρ.comp L.subtype) (V.perfect_normal_monodromy z K)
    rw [← Subgroup.map_map,show (⊤ : Subgroup L).map L.subtype = L by ext; simp,lie_matrixClosure_eq hl hr]
  refine (hf.image RationalChange.l).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,⟨g,hg,rfl⟩,V.loopChange_left z g⟩

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem finiteKernelImage_of_solvable (L : Subgroup (hf.loops z).ker) [L.FiniteIndex] [IsSolvable L] :
    V.FiniteKernelImage hf z :=
  V.finite_on_virtually_solvable_normal z _ L

theorem finiteKernelImage_of_finite [Finite (hf.loops z).ker] : V.FiniteKernelImage hf z :=
  (finite_coe_iff.mp (inferInstance : Finite (hf.loops z).ker)).image _

theorem finiteKernelImage_of_injective (hi : Injective (hf.loops z)) : V.FiniteKernelImage hf z := by
  refine (finite_singleton (1 : Mat r)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  have he : g = 1 := hi (hg.trans (map_one _).symm)
  simp only [he,map_one,mem_singleton_iff]

end ZilberPink.Coordinates.Variation
