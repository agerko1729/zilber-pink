import ZilberPink.RecordPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Arithmetic polynomials cannot vanish at a transcendental coordinate
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

theorem value_injective {u : Vec d} (h : AlgebraicIndependent ℚ u) : Injective (value u) := by
  have he : value u = (aeval u : RatPol d →ₐ[ℚ] ℂ).toRingHom := by
    ext i <;> simp [value,rationalMap]
  rw [he]
  exact algebraicIndependent_iff_injective_aeval.mp h

def arithmeticGeneric (u : Vec d) : Prop :=
  ∀ p : Pol d, p ≠ 0 → ArithmeticProjection.Algebraic p → eval u p ≠ 0

theorem arithmeticGeneric_of_independent {u : Vec d} (h : AlgebraicIndependent ℚ u) :
    arithmeticGeneric u := by
  intro p hp ha he
  obtain ⟨q,hq,g,hg⟩ := rational_multiple p hp ha
  have hn : value u q = 0 := by
    change eval u (rationalMap d q) = 0
    rw [hg,map_mul,he,zero_mul]
  exact hq (value_injective h (hn.trans (map_zero _).symm))

theorem arithmeticGeneric_line {w : ℂ} (hw : Transcendental ℚ w) :
    arithmeticGeneric (fun _ : Fin 1 => w) :=
  arithmeticGeneric_of_independent ((algebraicIndependent_singleton_iff (0 : Fin 1)).mpr hw)

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
