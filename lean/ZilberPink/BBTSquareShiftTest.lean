import ZilberPink.BBTSquareShifted
import ZilberPink.BBTSquareNodeArithmetic
import ZilberPink.CorrespondencePointArithmetic

/-!
# Special points over the singular values of the shifted pair
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set
noncomputable section

theorem point_special_iff (x : Space triple) :
    point x ∈ pair.data.special ↔ pair.pointOrbitRank x < 2 := by
  have hp := pair.period_point x
  have ha := pair.domain_point x
  have he := pair_ranks x
  have hn : point x ≠ whole _ := fun h => by rw [h,he.2.1] at hp; omega
  constructor
  · intro hs
    have hh := pair.domain_lt_of_special_smooth (smooth triple) hs (lt_of_le_of_ne (le_whole _) hn)
    rw [ha,he.2.2] at hh
    exact hh
  intro h Y hY heq
  have hwhole : Y = whole _ := by
    by_contra hne
    have hd := (model triple).height_lt_top (whole _)
    have h₁ := sdim_strictMono hd hY
    have h₂ := sdim_strictMono hd (lt_of_le_of_ne (le_whole Y) hne)
    have h₀ : 0 ≤ sdim (point x) := Int.natCast_nonneg _
    rw [sdim_whole] at h₂
    omega
  subst Y
  have hh := pair.domain_eq_smooth (smooth triple) (le_whole (point x)) heq.symm
  rw [ha,he.2.2] at hh
  exact h.ne hh

variable {x : Space triple}

theorem special_iff_match (hx : values x ∈ nodes) :
    point x ∈ pair.data.special ↔ PeriodMatch (first.f x) (second.f x) := by
  classical
  have hh (U : Parameter (model triple)) : U.f x ∉ twice := by simp [twice,U.nonzero x,U.ne_one x]
  have he : second.f x = first.f x - 1 := by simp [first,second,shifted]
  obtain ⟨h₁,h₂⟩ := nodes_nonexceptional (hh first) (hh second) he hx
  rw [point_special_iff,show pair.pointOrbitRank x = _ from first.pairRank_eq second x]
  by_cases h : PeriodMatch (first.f x) (second.f x) <;> simp [pairRank,h₁,h₂,h]

theorem match_of_diagonal (hx : values x = diagonal) : PeriodMatch (first.f x) (second.f x) := by
  have hh (U : Parameter (model triple)) : U.f x ∉ twice := by simp [twice,U.nonzero x,U.ne_one x]
  apply periodMatch_of_eq (hh first) (hh second)
  change values x 0 = values x 1
  rw [hx,diagonal_eq]
  rfl

theorem exists_regular_value : ∃ x : Space triple, values x ∉ nodes := by
  have h : row 0 ∈ quartic := row_mem (by norm_num [t])
  obtain ⟨x,hx⟩ := j_range.symm ▸ h
  exact ⟨x,by norm_num [hx,nodes,row,U,t]⟩

theorem product_atypical_iff (z : Space triple) (Y : Subvariety (Space triple)) :
    Y ∈ pair.atypicalBySheaf (smooth triple) (product_monodromy z) (product_level z).domain ↔
      ∃ x : Space triple, Y = point x ∧ values x ∈ nodes ∧ PeriodMatch (first.f x) (second.f x) := by
  rw [pair.atypicalBySheaf_eq,pair.atypicalByDimension_eq (smooth _) _ (product_level z).domain,
    Variation.chosenCombined,pair.chosenImageNumerical_eq,pair.imageNumerical_eq_smooth (smooth _),
    pair_numerical_empty,empty_union,pair.pathSpecial_eq_smooth (smooth _)]
  constructor
  · rintro ⟨hs,h⟩
    have hn : Y ≠ whole _ := by
      rintro rfl
      obtain ⟨x,hx⟩ := exists_regular_value
      exact hx ((product_singular_iff z x).mp (h ⟨x,mem_univ _,rfl⟩))
    obtain ⟨x,rfl⟩ := eq_point_of_lt_curve (smooth triple).1 (sdim_whole _).le hn
    have hx := (product_singular_iff z x).mp (h ⟨x,mem_singleton _,rfl⟩)
    exact ⟨x,rfl,hx,(special_iff_match hx).mp hs⟩
  rintro ⟨x,rfl,hx,hm⟩
  refine ⟨(special_iff_match hx).mpr hm,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_singleton_iff.mp hy,product_singular_iff]
  exact hx

end
end ZilberPink.Legendre.ShiftPlane
