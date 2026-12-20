import ZilberPink.DominantAct
import ZilberPink.DominantLegendre

/-!
# A dominant regular map to the Legendre line from an arithmetic base omits only algebraic values
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Factors

variable {A : ModelObj} (F : DominantMap A line)

theorem finite_omitted : ((range F.f)ᶜ).Finite := by
  have hc : IsClosed (closure ((range F.f)ᶜ) : Set (Space twice)) := isClosed_closure
  exact ((CofiniteTopology.isClosed_iff.mp hc).resolve_left F.omitted_not_dense).subset subset_closure

theorem algebraic_omitted (hA : A.M.StableOverAlgebraics) (y : line.X) (hy : y ∉ range F.f) :
    IsAlgebraic ℚ (coord y) := by
  have ht (σ : ArithmeticAut) : stable_line.act σ y ∉ range F.f := by
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (hA.act σ).surjective x
    rw [F.act hA stable_line PeriodSquare.diagonal_bound σ] at hx
    exact hy ⟨z,(stable_line.act σ).injective hx⟩
  apply algebraic_of_finite_orbit
  apply ((finite_omitted F).image coord).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨_,ht σ,congrFun (values_axis_act σ y) 0⟩

theorem transcendental_attained (hA : A.M.StableOverAlgebraics) {t : ℂ} (ht : Transcendental ℚ t) :
    ∃ x, coord (F.f x) = t := by
  have hn : t ∉ twice := by
    simp only [twice,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl)
    · exact ht isAlgebraic_zero
    exact ht isAlgebraic_one
  let y := of t hn
  have he : y ∈ range F.f := by
    by_contra h
    exact ht (algebraic_omitted F hA y h)
  obtain ⟨x,hx⟩ := he
  exact ⟨x,congrArg coord hx⟩
end
end ZilberPink.Legendre
