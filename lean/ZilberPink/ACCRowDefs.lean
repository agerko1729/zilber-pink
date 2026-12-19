import ZilberPink.ACCCoefficients
import ZilberPink.Period

/-!
# Bounded integral rows for complex matrix evaluations

The number of rows is the number of monomials. Padding
by zero permits ranks smaller than the ambient width.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open Coordinates

def evaluation (d : ℕ) (T : Mat r) : Fin (Poly.width r d) → ℂ :=
  fun i => Poly.applyAt T (Poly.basis ℂ r d i)

def BoundedRows (G : Set (Mat r)) (d H : ℕ) : Prop :=
  ∃ U : Fin (Poly.width r d) → Fin (Poly.width r d) → ℤ, (∀ i j, (U i j).natAbs ≤ H) ∧
    Submodule.span ℂ (Set.range (fun i j => (U i j : ℂ))) = Submodule.span ℂ (evaluation d '' G)

theorem evaluation_dot (T : Mat r) (x : Fin (Poly.width r d) → ℂ) :
    dotProduct (evaluation d T) x = Poly.applyAt T (Poly.decode ℂ r d x) := by
  rw [Poly.decode,Basis.equivFun_symm_apply,map_sum]
  simp only [dotProduct,evaluation,map_smul,smul_eq_mul,mul_comm]

theorem evaluation_integral (T : Mat r) (v : Fin (Poly.width r d) → ℤ) :
    dotProduct (evaluation d T) (fun j => (v j:ℂ)) =
      eval₂ (Int.castRingHom ℂ) (coordinates T) (Poly.decode ℤ r d v).val := by
  rw [evaluation_dot,← eval_map,Poly.map_decode]
  rfl

theorem BoundedRows.mono {G : Set (Mat r)} {H H' : ℕ} (h : BoundedRows G d H) (hle : H ≤ H') :
    BoundedRows G d H' := by
  obtain ⟨U,hU,he⟩ := h
  exact ⟨U,fun i j => (hU i j).trans hle,he⟩

def EquationsAgree (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ) (G : Set (Mat r)) : Prop :=
  ∀ p : Poly ℤ r d, (∀ g, eval₂ (Int.castRingHom R) (coordinates (τ g)) p.val = 0) ↔
    ∀ T ∈ G, eval₂ (Int.castRingHom ℂ) (coordinates T) p.val = 0

end MatrixRows

end
end ZilberPink.DyadicOrbit
