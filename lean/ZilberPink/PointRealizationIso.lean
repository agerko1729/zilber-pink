import ZilberPink.PointRealizationVarying
import ZilberPink.AffinePowerIso

/-! # Pointwise targets under finite covers and regular isomorphisms -/

namespace ZilberPink.Coordinates.WeightedVariation

open Set Function
noncomputable section

variable {A B C : ModelObj} (V : WeightedVariation A.M 0)

theorem fullMatchPoints_subset_of_cover {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f)
    (hs : Surjective f) (hc : IsCoveringMap hf.onPoints) (hh : ∀ x, (f ⁻¹' {x}).Finite) :
    V.fullMatchPoints C ⊆ V.fullMatchPoints B := by
  rintro x ⟨W,z,hW,y,hy⟩
  obtain ⟨u,rfl⟩ := hs y
  exact ⟨pullback hf W,u,(W.V.pullback_fullMonodromyLie_iff hf C.smooth B.smooth hs hc hh u).mpr
    (hW.at_point _),u,hy⟩

theorem fullMatchPoints_eq_of_iso (F : ModelObj.RegularIso B C) :
    V.fullMatchPoints B = V.fullMatchPoints C :=
  Subset.antisymm
    (V.fullMatchPoints_subset_of_cover F.symm.regular F.symm.map.surjective F.symm.covering F.symm.finite)
    (V.fullMatchPoints_subset_of_cover F.regular F.map.surjective F.covering F.finite)

end
end ZilberPink.Coordinates.WeightedVariation
