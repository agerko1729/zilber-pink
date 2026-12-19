import ZilberPink.BBTSquareShiftCount
import ZilberPink.BBTSquareModels

/-!
# New atypical points contributed by singularity of the shifted image
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set Function
noncomputable section

theorem diagonal_atypical (z : Space triple) {x : Space triple} (hx : x ∈ fiber 1) :
    point x ∈ (planeFactor z).imageAtypical ∧ point x ∉ pair.data.numerical := by
  have he := (values_diagonal_iff x).mpr hx
  have hn : values x ∈ nodes := by rw [he,nodes_eq]; exact mem_insert _ _
  exact ⟨(factor_atypical_iff z _).mpr ⟨x,rfl,hn,match_of_diagonal he⟩,by rw [pair_numerical_empty]; simp⟩

theorem point_inj : Injective (point : Space triple → Subvariety (Space triple)) := by
  intro x y h
  exact singleton_injective (congrArg (fun Y : Subvariety (Space triple) => (Y : Set (Space triple))) h)

theorem combined_bound (z : Space triple) : (planeFactor z).imageAtypical.Finite ∧
    4 ≤ (planeFactor z).imageAtypical.ncard ∧ (planeFactor z).imageAtypical.ncard ≤ 12 := by
  let S := pair.chosenPeriodMap (product_monodromy z) ⁻¹' pair.hodgeSingular (product_monodromy z)
  let T := (planeFactor z).imageAtypical
  have he : S.ncard = 12 := ncard_singular_parameters z
  have hf : (point '' S).Finite := (finite_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)).image point
  have hu : T ⊆ point '' S := by
    intro Y h
    obtain ⟨x,rfl,hx,_⟩ := (factor_atypical_iff z Y).mp h
    exact ⟨x,(product_singular_iff z x).mpr hx,rfl⟩
  have hl : point '' fiber 1 ⊆ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact (diagonal_atypical z hx).1
  have h := hf.subset hu
  have ha := ncard_le_ncard hl h
  have hb := ncard_le_ncard hu hf
  rw [ncard_image_of_injective _ point_inj,ncard_fiber (by norm_num) (by norm_num)] at ha
  rw [ncard_image_of_injective _ point_inj,he] at hb
  exact ⟨h,ha,hb⟩

theorem combined_ne_numerical (z : Space triple) :
    pair.atypicalBySheaf (smooth triple) (product_monodromy z) (product_level z).domain ≠ pair.data.numerical := by
  rw [← (planeFactor z).imageAtypical_eq (product_level z).domain,pair_numerical_empty]
  intro h
  have he := (combined_bound z).2.1
  rw [h,ncard_empty] at he
  omega

end
end ZilberPink.Legendre.ShiftPlane
