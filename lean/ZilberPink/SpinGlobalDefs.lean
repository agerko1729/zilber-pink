import ZilberPink.InfinitesimalOrders
import ZilberPink.HiggsScalarDerivation

/-!
# Local comparison for coefficients moving by a derivation

The arithmetic velocity removes the variation of the
argument. Local corrections for the resulting inhomogeneous
equation need only be unique modulo scalar matrices.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ}

def arithVel (δ : ArithmeticDerivation) (A : ℂ → Mat r) (t : ℂ) : Mat r :=
  (A t).map δ - δ t • deriv A t

def LocalCorrections (P : Finset ℂ) (A B : ℂ → Mat r) : Prop :=
  ∃ K : (ℂ → Mat r) → ℂ → Prop,
    (∀ F t, t ∉ P → K F t → ∀ᶠ z in 𝓝 t, K F z) ∧
    (∀ t ∉ P, ∀ᶠ z in 𝓝[≠] t, ∃ F, K F z ∧ ∀ᶠ u in 𝓝 z, SolvesAt A B F u) ∧
    (∀ t ∉ P, ∀ F G, K F t → K G t → (∀ᶠ u in 𝓝 t, SolvesAt A B F u) →
      (∀ᶠ u in 𝓝 t, SolvesAt A B G u) → ∃ c : ℂ, F t - G t = c • (1 : Mat r))

end
end ZilberPink.Fuchsian.Infinitesimal
