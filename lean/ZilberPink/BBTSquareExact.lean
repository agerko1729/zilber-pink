import ZilberPink.BBTSquareShiftBounds
import ZilberPink.BBTSquareShiftCoordinates
import ZilberPink.NodeHeckeExclusion

/-!
# Exactly four atypical parameters for the shifted Legendre pair

The numerical class is empty. Of the three singular period classes,
only the diagonal class contributes special points. The two other
classes are excluded by the congruence for Hecke correspondences
modulo seven.
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set
noncomputable section

theorem special_at_node_iff {x : Space triple} (hx : values x ∈ nodes) :
    point x ∈ pair.data.special ↔ values x = diagonal := by
  rw [special_iff_match hx]
  refine ⟨fun h => ?_,match_of_diagonal⟩
  by_contra hn
  obtain ⟨he,hs⟩ := offDiagonal hx hn
  exact not_periodMatch_offDiagonal (first.nonzero x) (first.ne_one x) (second.nonzero x) (second.ne_one x) he hs h

theorem factor_atypical_eq (z : Space triple) :
    (planeFactor z).imageAtypical = point '' fiber 1 := by
  ext Y
  constructor
  · intro h
    obtain ⟨x,rfl,hx,hm⟩ := (factor_atypical_iff z Y).mp h
    have he := (special_at_node_iff hx).mp ((special_iff_match hx).mpr hm)
    exact ⟨x,(values_diagonal_iff x).mp he,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact (diagonal_atypical z hx).1

theorem product_atypical_eq (z : Space triple) :
    pair.atypicalBySheaf (smooth triple) (product_monodromy z) (product_level z).domain = point '' fiber 1 :=
  ((planeFactor z).imageAtypical_eq (product_level z).domain).symm.trans (factor_atypical_eq z)

theorem product_atypical_ncard (z : Space triple) :
    (pair.atypicalBySheaf (smooth triple) (product_monodromy z) (product_level z).domain).ncard = 4 := by
  rw [product_atypical_eq,ncard_image_of_injective _ point_inj,ncard_fiber (by norm_num) (by norm_num)]

theorem product_atypical_locus (z : Space triple) :
    locus (pair.atypicalBySheaf (smooth triple) (product_monodromy z) (product_level z).domain) =
      {x | (2*coord x-1)^2 = 5 ∨ (2*coord x-3)^2 = 5} := by
  rw [product_atypical_eq]
  ext x
  change x ∈ locus (point '' fiber 1) ↔ (2*coord x-1)^2 = 5 ∨ (2*coord x-3)^2 = 5
  rw [← diagonal_coordinates]
  constructor
  · intro h
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := mem_iUnion₂.mp h
    exact (mem_singleton_iff.mp he).symm ▸ hy
  exact fun hx => mem_iUnion₂.mpr ⟨point x,⟨x,hx,rfl⟩,mem_singleton x⟩

end
end ZilberPink.Legendre.ShiftPlane
