import ZilberPink.AnalyticGermRing

/-!
# Reduced locally ringed spaces of analytic functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {U V : Opens B} {x : B}

theorem local_stalk (x : B) : IsLocalRing (H.presheaf.stalk x) := by
  letI := H.nontrivial_stalk x
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  obtain ⟨U,hx,g,rfl⟩ := H.presheaf.exists_germ_eq a
  let f : H.sections U := g
  by_cases h : f.1 ⟨x,hx⟩ = 0
  · right
    have hn : (1-f).val ⟨x,hx⟩ ≠ 0 := by
      change 1 - f.1 ⟨x,hx⟩ ≠ 0
      rw [h,sub_zero]
      exact one_ne_zero
    have hh := H.germ_isUnit hx (1-f) hn
    rw [map_sub,map_one] at hh
    exact hh
  · exact Or.inl (H.germ_isUnit hx f h)

theorem reduced_stalk (x : B) : IsReduced (H.presheaf.stalk x) := by
  constructor
  rintro a ⟨n,hn⟩
  obtain ⟨U,hx,g,rfl⟩ := H.presheaf.exists_germ_eq a
  let f : H.sections U := g
  have he : H.germ hx (f^n) = H.germ hx 0 := by rw [map_pow,map_zero]; exact hn
  change H.germ hx f = 0
  rw [← map_zero (H.germ hx)]
  apply (H.germ_iff hx hx f 0).mpr
  filter_upwards [(H.germ_iff hx hx (f^n) 0).mp he] with y hy
  obtain ⟨hu,_,h⟩ := hy
  refine ⟨hu,hu,?_⟩
  exact eq_zero_of_pow_eq_zero (show (f.1 ⟨y,hu⟩)^n = 0 from h)

def space : AlgebraicGeometry.LocallyRingedSpace where
  carrier := B
  presheaf := H.presheaf
  IsSheaf := H.sheaf.2
  isLocalRing := H.local_stalk

theorem reduced (x : H.space) : IsReduced (H.space.presheaf.stalk x) := H.reduced_stalk x

end AnalyticFunctions
end
end ZilberPink.Coordinates
