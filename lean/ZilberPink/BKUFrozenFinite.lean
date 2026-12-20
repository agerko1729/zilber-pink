import ZilberPink.BKUFrozenTwo
import ZilberPink.LegendreReciprocalTests
import ZilberPink.MRMoving

/-!
# Finitely many complex optima for the frozen reciprocal system
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

private def slots : Fin 2 → Line → Space twice := ![first, first ∘ forward]

private theorem slots_regular (i : Fin 2) : base.M.RegularInCharts Factors.line.M (slots i) := by
  fin_cases i
  · exact regular_first
  exact regular_first.comp regular_forward

private def twoParameters : Factors.Parameters (Factors.pair left right) (Factors.values slots) := by
  have he : Factors.values slots = fun x => ![left.f x,right.f x] := by
    funext x i
    fin_cases i <;> rfl
  rw [he]
  exact Factors.pairParameters left right

/-- Both fixed parameters are transcendental since the change of parameter
has a rational inverse. The full-rank triple argument applies even though
the two constants are algebraically dependent. -/
theorem finiteOptima_frozen_system (u : Line) (hu : ¬ IsAlgebraic ℚ (coord u)) :
    (system.frozenPair u).FiniteOptima := by
  apply twoParameters.finiteOptima_frozen_two (B:=base) slots_regular (sdim_whole poles).le u
  intro i
  fin_cases i
  · exact hu
  change ¬ IsAlgebraic ℚ (F (coord u))
  intro h
  apply hu
  rw [← G_F (coord_notMem u),G,div_eq_mul_inv]
  have h₂ : IsAlgebraic ℚ (2:ℂ) := by
    simpa using (isAlgebraic_algebraMap (A:=ℂ) (2:ℚ))
  exact (isAlgebraic_one.add h).mul (h₂.sub h).inv

/-- The moving adjoint is locally represented by the original system.
This relation persists after the same fiber is adjoined to both. -/
theorem finiteOptima_frozen_moving {z : Line} (D : system.MonodromySplit (smooth poles) z)
    (u : Line) (hu : ¬ IsAlgebraic ℚ (coord u)) :
    (D.moving.variation.frozenPair u).FiniteOptima := by
  let U := Factors.pair left right
  let T := D.moving.weighted
  have he : system.LoopMap system z LinearMap.id := fun _ => rfl
  have h : U.V.LocalHodgeRepresentation T.V := he.moving_representation rfl D
  have hp : (FrozenOne.pair U u).V.LocalHodgeRepresentation (FrozenOne.pair T u).V :=
    WeightedVariation.representation_plus (WeightedVariation.representation_freeze (U:=U) (U':=T) h u) h
  exact hp.finiteOptima base.smooth (finiteOptima_frozen_system u hu)

end
end ZilberPink.Legendre.Reciprocal
