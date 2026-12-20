import ZilberPink.HeckeSurfaceGeneric
import ZilberPink.FrozenOneSquare

/-!
# Parameters after adjoining a constant copy of one fiber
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
