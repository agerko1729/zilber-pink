import ZilberPink.EmbeddedSystem
import ZilberPink.EmbeddedArithmetic
import ZilberPink.RelativePointFiniteness

/-!
# A rational-base test for optimal singletons on the whole affine open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

def RationalBase : Prop := ∃ q : RationalPolynomial E.d, rationalMap E.d q = E.p

def optimalPoints : Set E.B.X := {x | point x ∈ optima E.V.data.e univ}

theorem RationalBase.stable {E : EmbeddedSystem} (hr : E.RationalBase) : E.B.M.StableOverAlgebraics := by
  obtain ⟨q,hq⟩ := hr
  exact AffinePrincipal.stable _ (hq ▸ rationalMap_algebraic q) _

private theorem injective_point : Injective (point : E.B.X → Subvariety E.B.X) := by
  intro x y he
  exact (show x ∈ (point y : Set E.B.X) from he ▸ (show x ∈ (point x : Set E.B.X) from rfl))

theorem finite_optimal_iff_height : E.optimalPoints.Finite ↔
    ∃ H : ℕ, ∀ x ∈ E.optimalPoints, E.V.intrinsicHeight (point x) ≤ H := by
  constructor
  · intro h
    obtain ⟨H,hH⟩ := (h.image fun x => E.V.intrinsicHeight (point x)).bddAbove
    exact ⟨H,fun x hx => hH ⟨x,hx,rfl⟩⟩
  rintro ⟨H,hH⟩
  have h := E.V.finite_optima_height E.B.smooth isClosed_univ H
  have he : inside (univ : Set E.B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [he] at h
  exact (h.preimage (injective_point E).injOn).subset fun x hx => ⟨hx,hH x hx⟩

theorem finite_optimal_of_finite (h : E.V.FiniteOptima) : E.optimalPoints.Finite := by
  have hf := h univ isClosed_univ
  have he : inside (univ : Set E.B.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [he] at hf
  exact hf.preimage (injective_point E).injOn

end EmbeddedSystem

/-- Constant Hodge structures and arbitrary Hodge indices are allowed.
Optimality is relative to the whole base. -/
def RationalPointTest : Prop := ∀ E : EmbeddedSystem, E.RationalBase → E.optimalPoints.Finite

theorem RationalWholeTest.pointTest (h : RationalWholeTest) : RationalPointTest :=
  fun E he => E.finite_optimal_of_finite (h.finiteOptima E.B he.stable E.V)
end
end ZilberPink.Coordinates
