import ZilberPink.BBTSquareQuarticImage
import ZilberPink.BBTSquareNodes

/-!
# Equations of the fibers over the singular values
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set
noncomputable section

theorem diagonal_iff {s : ℂ} (hs : t s ≠ 0) : row s = diagonal ↔ t s = 1 := by
  constructor
  · intro h
    have he := (row_id hs).2
    rw [h] at he
    simp only [c,e,diagonal,u_pack,v_pack] at he
    linear_combination he/3
  intro h
  norm_num [row,U,V,h,diagonal]

theorem node_iff_parameter {s : ℂ} (hs : t s ≠ 0) : row s ∈ nodes ↔ t s = 1 ∨ t s = 4 ∨ t s = 1/2 := by
  constructor
  · rintro (⟨hu,hv⟩ | ⟨hu,_⟩)
    · exact Or.inl ((diagonal_iff hs).mp ((pack_uv _).symm.trans (congrArg₂ pack hu hv)))
    right
    rw [row,u_pack] at hu
    have he := (row_id hs).1
    rw [hu] at he
    have ht : (t s - 4)*(t s - 1/2) = 0 := by linear_combination he
    simpa only [mul_eq_zero,sub_eq_zero] using ht
  intro h
  apply (node_iff (row_mem hs)).mpr
  have he := (row_id hs).2
  rcases h with h | h | h
  · simpa only [h,one_mul] using he
  all_goals
    have hc : c (row s) = 0 := by norm_num [c,row,U,h]
    rw [hc] at he ⊢
    exact ((mul_eq_zero.mp he.symm).resolve_left hs).symm

def fiber (a : ℂ) : Set (Space triple) :=
  {x | (coord x - 1)^4 - (2+a)*(coord x - 1)^2 + 1 = 0}

theorem mem_fiber (a : ℂ) (x : Space triple) : x ∈ fiber a ↔ t (parameter (coord x - 1)) = a := by
  let y := coord x - 1
  have hy : y ≠ 0 := second.nonzero x
  have he : t (parameter y) - a = (y^4 - (2+a)*y^2 + 1)/y^2 := by
    unfold t parameter
    field_simp
    ring
  rw [← sub_eq_zero,he]
  exact ⟨fun h => by rw [show y^4 - (2+a)*y^2 + 1 = 0 from h,zero_div],
    fun h => (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hy)⟩

theorem values_diagonal_iff (x : Space triple) : values x = diagonal ↔ x ∈ fiber 1 := by
  obtain ⟨hs,he⟩ := row_eq_values x
  rw [← he,diagonal_iff hs,mem_fiber]

theorem values_node_iff (x : Space triple) :
    values x ∈ nodes ↔ x ∈ fiber 1 ∨ x ∈ fiber 4 ∨ x ∈ fiber (1/2) := by
  obtain ⟨hs,he⟩ := row_eq_values x
  rw [← he,node_iff_parameter hs,mem_fiber,mem_fiber,mem_fiber]

end
end ZilberPink.Legendre.ShiftPlane
