import ZilberPink.HeckeSurfaceGeneric
import ZilberPink.FrozenOneSquare
import ZilberPink.BKUFrozenTriple
import ZilberPink.PeriodFactorRealization
import ZilberPink.LegendreReciprocalTests
import ZilberPink.MRMoving

/-!
# Finitely many complex optima for the frozen reciprocal system
-/

/-!
## Parameters after adjoining a constant copy of one fiber
-/

namespace ZilberPink.Legendre.Factors

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

variable {I : Type} {B : ModelObj} {W : WeightedVariation B.M 1} {f : I → B.X → Space twice}

/-- The slots on the left come from the frozen fiber. -/
def freezeSlots (f : I → B.X → Space twice) (u : B.X) : I ⊕ I → B.X → Space twice :=
  Sum.elim (fun i _ => f i u) f

theorem freezeSlots_regular (hf : ∀ i, B.M.RegularInCharts line.M (f i)) (u : B.X) :
    ∀ j, B.M.RegularInCharts line.M (freezeSlots f u j) := by
  rintro (i | i)
  · exact B.M.regular_const _ (f i u)
  exact hf i

def Parameters.frozenPair (P : Parameters W (values f)) (u : B.X) :
    Parameters (FrozenOne.pair W u) (values (freezeSlots f u)) where
  avoids x j := by
    rcases j with i | i
    · exact P.avoids u i
    exact P.avoids x i
  factors x := by
    have he : periods (values (freezeSlots f u) x) =
        Sum.elim (periods (values f u)) (periods (values f x)) := by
      funext j
      cases j <;> rfl
    rw [he]
    exact (P.factors u).plus (P.factors x)

end
end ZilberPink.Legendre.Factors

/-!
## Finiteness after freezing two transcendental Legendre parameters
-/

namespace ZilberPink.Legendre.Factors

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine

variable {B : ModelObj} {W : WeightedVariation B.M 1} {f : Fin 2 → B.X → Space twice}

theorem Parameters.finiteOptima_frozen_two (P : Parameters W (values f))
    (hf : ∀ i, B.M.RegularInCharts line.M (f i)) (hd : sdim (whole B.X) ≤ 1)
    (u : B.X) (hu : ∀ i, ¬ IsAlgebraic ℚ (coord (f i u))) :
    (W.V.frozenPair u).FiniteOptima := by
  classical
  apply (W.V.frozenPair u).finiteOptima_of_whole_curve B.smooth hd
  let J : Finset (Fin 2 ⊕ Fin 2) := Finset.univ.image Sum.inr
  have hJ : J.card ≤ 2 := Finset.card_image_le.trans (by simp)
  apply DisjointCusp.finite_curve_of_two_moving (S:=B) (Y:=whole B.X)
    (P.frozenPair u) (freezeSlots_regular hf u) hd J hJ
  rintro (i | i) hi
  · exact ⟨coord (f i u),hu i,fun _ _ => rfl⟩
  exact (hi (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)).elim

end
end ZilberPink.Legendre.Factors

/-! ## The frozen reciprocal system -/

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
