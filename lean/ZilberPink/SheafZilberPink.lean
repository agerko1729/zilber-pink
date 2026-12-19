import ZilberPink.SheafHodgeInverse
import ZilberPink.MovingImmersiveTests

/-!
# Zilber–Pink with an integral sheaf and a sectionwise transverse Hodge filtration
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- The lattice is a sheaf of abelian groups on the classical
base. Period closure, regular germs, and specialness are computed
in the Hodge atlas obtained from the chosen local sections. -/
def SheafZilberPinkConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : SheafVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : D.variation.monodromyGroup z ≤ Γ),
    D.variation.ArithmeticLevel B.smooth z Γ → FiniteUnion (D.variation.atypicalByDimension hΓ)

theorem sheafZilberPink_iff : SheafZilberPinkConjecture ↔ ZilberPinkConjecture := by
  constructor
  · intro h X _ _ n M hs r V
    have ht := h ⟨X,n,M,hs⟩ r (V.toSheaf hs)
    rwa [V.toSheaf_variation hs] at ht
  · intro h B r D
    exact h B.X _ B.M B.smooth r D.variation

theorem sheafZilberPink_iff_moving : SheafZilberPinkConjecture ↔ MovingGenericBound :=
  sheafZilberPink_iff.trans zilberPink_iff_moving_generic_bound

theorem sheafZilberPink_of_jets (h : MovingJetTests) : SheafZilberPinkConjecture :=
  sheafZilberPink_iff.mpr (zilberPink_of_moving_jets h)
end
end ZilberPink.Coordinates
