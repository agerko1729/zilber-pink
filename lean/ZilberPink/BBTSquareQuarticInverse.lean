import ZilberPink.BBTSquareQuartic

/-!
# An inverse away from three points of the shifted quartic
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set Filter Function
open scoped Topology
noncomputable section

variable {p : Vec 2} {s : ℂ}

theorem regular_parameter (hp : p ∈ quartic) (hn : c p ≠ e p) :
    t (inv p) ≠ 0 ∧ row (inv p) = p := by
  change (c p)^2 - (u p - 5)*c p*e p + 2*(e p)^2 = 0 at hp
  have he : e p ≠ 0 := by
    intro h
    rw [h] at hp hn
    apply hn
    exact sq_eq_zero_iff.mp (by linear_combination hp)
  let T := c p / e p
  have hT : c p = T * e p := (div_mul_cancel₀ _ he).symm
  have hU : T^2 - (u p - 5)*T + 2 = 0 := by
    unfold T
    field_simp
    linear_combination hp
  have ht : T ≠ 0 := by intro h; norm_num [h] at hU
  have hh : T-1 ≠ 0 := by
    intro h
    apply hn
    rw [hT,sub_eq_zero.mp h,one_mul]
  have hv : (v p)^2*T^2 = (T+4)*(T-1)^2 := by
    unfold c e at hT
    linear_combination -T * hT - (T+2)*hU
  have hi : inv p = v p * T / (T-1) := by
    unfold inv
    apply (div_eq_div_iff (sub_ne_zero.mpr hn) hh).mpr
    rw [hT]
    ring
  have hs : t (inv p) = T := by
    rw [hi,t]
    field_simp
    linear_combination hv
  have hu' : U (inv p) = u p := by
    rw [U,hs]
    field_simp
    linear_combination hU
  have hv' : V (inv p) = v p := by
    rw [V,hs,hi]
    field_simp
  exact ⟨hs ▸ ht,by rw [row,hu',hv',pack_uv]⟩

theorem node_parameter (hp : p ∈ nodes) :
    ∃ s : ℂ, (t s = 1 ∨ t s = 4) ∧ row s = p := by
  rcases hp with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:ℂ) (by decide : 0 < 2)
    have ht : t s = 1 := by norm_num [t,hs]
    refine ⟨s,Or.inl ht,?_⟩
    rw [row,← pack_uv p,hu,hv]
    norm_num [U,V,ht]
  let s := 4 * v p / 3
  have ht : t s = 4 := by unfold t s; linear_combination 16/9*hv
  refine ⟨s,Or.inr ht,?_⟩
  have hu' : U s = u p := by norm_num [U,ht,hu]
  have hv' : V s = v p := by rw [V,ht]; unfold s; ring
  rw [row,hu',hv',pack_uv]

theorem exists_parameter (hp : p ∈ quartic) : ∃ s, t s ≠ 0 ∧ row s = p := by
  by_cases h : c p = e p
  · obtain ⟨s,hs,he⟩ := node_parameter ((node_iff hp).mpr h)
    exact ⟨s,by rcases hs with h | h <;> norm_num [h],he⟩
  exact ⟨inv p,regular_parameter hp h⟩

end
end ZilberPink.Legendre.ShiftPlane
