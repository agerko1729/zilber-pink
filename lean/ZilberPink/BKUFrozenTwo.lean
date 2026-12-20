import ZilberPink.BKUFrozenParameters
import ZilberPink.BKUFrozenTriple
import ZilberPink.PeriodFactorRealization

/-!
# Finiteness after freezing two transcendental Legendre parameters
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
