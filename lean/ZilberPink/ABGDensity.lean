import ZilberPink.ABGMatrix
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Identifying the polynomial quotient under arithmetic density

Containment and density in a supplied locus are hypotheses.
For any given degree it suffices to test polynomials with
integral dyadic coefficients up to that degree.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open MvPolynomial
noncomputable section

local notation "R" => ℤ_[2]
variable {Γ : Type} [Group Γ] {r : ℕ}
local notation "I" => Fin r × Fin r
local notation "M" => Matrix (Fin r) (Fin r) R
variable (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ)

variable {K : Type} [Field K] [Algebra R K] (G : Set (Matrix (Fin r) (Fin r) K))

def evaluate : restrictTotalDegree I R d →ₗ[R] (G → K) :=
  (LinearMap.pi fun T : G => (aeval (coordinates T.val)).toLinearMap).comp (restrictTotalDegree I R d).subtype

def DenseAtDegree : Prop :=
  ∀ p : MvPolynomial I R, p.totalDegree ≤ d → (∀ g, eval (coordinates (τ g)) p = 0) →
    ∀ T ∈ G, eval₂ (algebraMap R K) (coordinates T) p = 0

theorem kernel_eq (hK : Function.Injective (algebraMap R K))
    (hτ : ∀ g, (τ g).map (algebraMap R K) ∈ G) (hd : DenseAtDegree τ d G) :
    (evaluate d G).ker = (restriction τ d).ker := by
  ext p
  change evaluate d G p = 0 ↔ restriction τ d p = 0
  constructor
  · intro h
    funext g
    apply hK
    have he := congrFun h ⟨_,hτ g⟩
    change eval₂ (algebraMap R K) (algebraMap R K ∘ coordinates (τ g)) p.val = 0 at he
    change algebraMap R K (eval (coordinates (τ g)) p.val) = algebraMap R K 0
    rw [map_zero,eval₂_comp]
    exact he
  · intro h
    funext T
    exact hd p.val ((mem_restrictTotalDegree _ _ _).mp p.property) (fun g => congrFun h g) _ T.property

theorem exists_quotient_equiv (hK : Function.Injective (algebraMap R K))
    (hτ : ∀ g, (τ g).map (algebraMap R K) ∈ G) (hd : DenseAtDegree τ d G) :
    ∃ e : (restrictTotalDegree I R d ⧸ (evaluate d G).ker) ≃ₗ[R] lattice τ d,
      ∀ p g, (action τ d).row g (e ((evaluate d G).ker.mkQ p)) = eval (coordinates (τ g)) p.val := by
  rw [kernel_eq τ d G hK hτ hd]
  refine ⟨(restriction τ d).quotKerEquivRange,fun p g => ?_⟩
  rw [row_eq]
  exact congrFun ((restriction τ d).quotKerEquivRange_apply_mk p) g

end
end ZilberPink.DyadicOrbit.MatrixRows
