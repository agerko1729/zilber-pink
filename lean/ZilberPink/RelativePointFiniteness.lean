import ZilberPink.RelativeMaximalInduction

/-!
# Three equivalent tests of optimal finiteness for a fixed integral variation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

theorem finiteOptima_iff_relativePoints : V.FiniteOptima ↔ V.RelativePointTest :=
  ⟨fun h Y _ => V.not_dense_of_finite_maximalDropsIn Y (V.finite_maximalDropsIn h Y),
    RelativePointTest.finiteOptima⟩

theorem finiteOptima_iff_finite_relativePoints : V.FiniteOptima ↔
    ∀ Y, V.data.p Y = sdim Y → (V.maximalDropsIn Y).Finite :=
  ⟨fun h Y _ => V.finite_maximalDropsIn h Y,
    fun h => V.finiteOptima_iff_relativePoints.mpr fun Y he => V.not_dense_of_finite_maximalDropsIn Y (h Y he)⟩

theorem finite_relative_below (Y : Subvariety A.X) (H : ℕ) :
    {x ∈ V.maximalDropsIn Y | V.intrinsicHeight (point x) ≤ H}.Finite := by
  have hi : Injective (point : A.X → Subvariety A.X) := by
    intro x y he
    have hm : x ∈ (point y : Set A.X) := he ▸ (show x ∈ (point x : Set A.X) from rfl)
    exact hm
  exact ((V.finite_optima_height A.smooth Y.isClosed H).preimage hi.injOn).subset
    fun x hx => ⟨V.maximalDropsIn_optimal hx.1,hx.2⟩

theorem finiteOptima_iff_relativeHeight : V.FiniteOptima ↔
    ∀ Y, V.data.p Y = sdim Y → ∃ H, ∀ x ∈ V.maximalDropsIn Y, V.intrinsicHeight (point x) ≤ H := by
  rw [V.finiteOptima_iff_finite_relativePoints]
  constructor
  · intro h Y he
    obtain ⟨H,hH⟩ := ((h Y he).image fun x => V.intrinsicHeight (point x)).bddAbove
    exact ⟨H,fun x hx => hH ⟨x,hx,rfl⟩⟩
  intro h Y he
  obtain ⟨H,hH⟩ := h Y he
  exact (V.finite_relative_below Y H).subset fun x hx => ⟨hx,hH x hx⟩

end Variation
end
end ZilberPink.Coordinates
