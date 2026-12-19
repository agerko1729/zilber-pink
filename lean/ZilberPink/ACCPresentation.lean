import ZilberPink.ACCPolynomials
import ZilberPink.ACCQuotient

/-!
# Presenting the lattice of polynomial functions on a matrix image

Restriction to the supplied group is a separating
quotient of the fixed monomial representation.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

open ShortRows

local instance : Infinite R := Infinite.of_injective (fun n : ℕ => (n:R)) Nat.cast_injective

variable (τ : Γ →* Matrix (Fin r) (Fin r) R) (d : ℕ)

def coefficientHom : Γ →* (Space (Poly.width r d) ≃ₗ[R] Space (Poly.width r d)) where
  toFun g := (Poly.decode R r d).trans ((Poly.representation τ d g).trans (Poly.decode R r d).symm)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    simp
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    simp

def coefficientAction : Action Γ (Space (Poly.width r d)) :=
  ⟨coefficientHom τ d,test (Poly.initial r d)⟩

theorem coefficient_row (g : Γ) (v : Space (Poly.width r d)) :
    (coefficientAction τ d).row g v = Poly.applyAt (τ g) (Poly.decode R r d v) := by
  change test (Poly.initial r d) (coefficientHom τ d g v) = _
  rw [← Poly.eval_initial]
  change Poly.applyAt 1 (Poly.decode R r d ((Poly.decode R r d).symm (Poly.translate (τ g) (Poly.decode R r d v)))) = _
  rw [LinearEquiv.apply_symm_apply,Poly.evaluate,one_mul]

def project : Space (Poly.width r d) →ₗ[R] lattice τ d :=
  (restriction τ d).rangeRestrict.comp (Poly.decode R r d).toLinearMap

theorem presentation : (coefficientAction τ d).Presentation (action τ d) (project τ d) where
  surjective y := by
    obtain ⟨p,hp⟩ := y.property
    refine ⟨(Poly.decode R r d).symm p,Subtype.ext ?_⟩
    change restriction τ d (Poly.decode R r d ((Poly.decode R r d).symm p)) = y.val
    rwa [LinearEquiv.apply_symm_apply]
  rows g x := by rw [row_eq,coefficient_row]; rfl
  separates := separates τ d

theorem index_coefficients : (action τ d).index = (coefficientAction τ d).saturatedIndex :=
  (presentation τ d).index_eq

end MatrixRows

end
end ZilberPink.DyadicOrbit
