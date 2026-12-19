import ZilberPink.LocalLieExp
import ZilberPink.ConstantRank

/-!
# Lifting through a map of full rank

If the map factors through a space whose dimension is
bounded by its rank, the inner map has a holomorphic
local right inverse.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module
open scoped Topology
noncomputable section

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem section_of_factor {f : E → F} {g : F → H} {p : E → H}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g (f 0)) (he : p =ᶠ[𝓝 0] g ∘ f)
    (hd : finrank ℂ F ≤ finrank ℂ (fderiv ℂ p 0).toLinearMap.range) :
    ∃ s : F → E, AnalyticAt ℂ s (f 0) ∧ s (f 0) = 0 ∧ ∀ᶠ y in 𝓝 (f 0), f (s y) = y := by
  letI := FiniteDimensional.complete ℂ E
  letI := FiniteDimensional.complete ℂ F
  let V := (fderiv ℂ f 0).toLinearMap.range
  have ht : finrank ℂ F ≤ finrank ℂ V := by
    rw [he.fderiv_eq,fderiv_comp _ hg.differentiableAt hf.differentiableAt] at hd
    change finrank ℂ F ≤ finrank ℂ ((fderiv ℂ g (f 0)).toLinearMap.comp (fderiv ℂ f 0).toLinearMap).range at hd
    rw [LinearMap.range_comp] at hd
    exact hd.trans (Submodule.finrank_map_le _ _)
  have hV : V = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm V.finrank_le ht)
  have hr := hf.hasStrictFDerivAt.map_nhds_eq_of_surj hV
  obtain ⟨P,s,hs,h₀,_,he⟩ := ConstantRank.exists_slice hf
    (.of_forall (fun y => (fderiv ℂ f y).toLinearMap.range.finrank_le.trans ht))
  refine ⟨s ∘ P,hs.comp (P.analyticAt _),h₀,?_⟩
  rw [← hr,eventually_map]
  exact he.symm

end
end ZilberPink.Coordinates.Jets
