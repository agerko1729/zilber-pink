import ZilberPink.LegendreAlgebraicity
import ZilberPink.TransvectionClassification
import ZilberPink.PeriodSheafAtypical

/-!
# At most one simultaneous exception for a line not defined over the algebraic numbers
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine
namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (ha : a ≠ 0) (hA : ∀ x, A.f x = a * coord x + b)
    (hB : ∀ x, B.f x = c * coord x + d)

include ha hA hB

theorem relation_defined {x y : Space P} (hx : x ∈ simultaneous A B) (hy : y ∈ simultaneous A B)
    (hn : x ≠ y) : IsAlgebraic ℚ (c/a) ∧ IsAlgebraic ℚ (d - c/a*b) := by
  have hh : A.f x - A.f y ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [hA,hA]
    exact fun he => hn (coord_injective (mul_left_cancel₀ ha (add_right_cancel he)))
  have hu : c/a = (B.f x - B.f y) / (A.f x - A.f y) := by
    apply (div_eq_div_iff ha hh).mpr
    rw [hA,hA,hB,hB]
    ring
  have hv : d - c/a*b = B.f x - c/a*A.f x := by
    rw [hA,hB]
    field_simp
    ring
  have hu' : IsAlgebraic ℚ (c/a) := by
    rw [hu,div_eq_mul_inv]
    exact ((exceptional_algebraic hx.2).sub (exceptional_algebraic hy.2)).mul
      ((exceptional_algebraic hx.1).sub (exceptional_algebraic hy.1)).inv
  rw [hv]
  exact ⟨hu',(exceptional_algebraic hx.2).sub (hu'.mul (exceptional_algebraic hx.1))⟩

theorem subsingleton_simultaneous (hn : ¬(IsAlgebraic ℚ (c/a) ∧ IsAlgebraic ℚ (d-c/a*b))) :
    (simultaneous A B).Subsingleton := by
  intro x hx y hy
  by_contra h
  exact hn (relation_defined ha hA hB hx hy h)

theorem finite_complex_affine (hc : c ≠ 0) (hn : ¬(IsAlgebraic ℚ (c/a) ∧ IsAlgebraic ℚ (d-c/a*b)))
    {z : Space P} {Γ : Subgroup (RationalChange 4)}
    (hg : (A.variation.directSum B.variation rfl).monodromyGroup z ≤ Γ)
    (hl : (A.variation.directSum B.variation rfl).DomainLevel (smooth _) z Γ) :
    FiniteUnion ((A.variation.directSum B.variation rfl).atypicalBySheaf (smooth _) hg hl) := by
  rw [Variation.atypicalBySheaf_eq,finite_affine_pair_iff ha hA hc hB hg hl]
  exact Or.inr (subsingleton_simultaneous ha hA hB hn).finite

end Parameter
end
end ZilberPink.Legendre
