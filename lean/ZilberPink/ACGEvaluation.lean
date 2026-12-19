import ZilberPink.ACCRowDefs
import ZilberPink.ACCEquations
import ZilberPink.ABWField

/-!
# Scalar extension of the evaluation rows

A field embedding is used only to read integral polynomial
relations and linear spans.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Coordinates ShortRows MvPolynomial
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ}
    (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (f : ℚ_[2] →+* ℂ)

def onIntegers : ℤ_[2] →+* ℂ := f.comp (algebraMap ℤ_[2] ℚ_[2])

theorem onIntegers_injective : Function.Injective (onIntegers f) :=
  f.injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])

def inComplex : Γ →* Mat r where
  toFun g := (τ g).map (onIntegers f)
  map_one' := by rw [map_one,Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' _ _ := by rw [map_mul,Matrix.map_mul]

theorem eval_inComplex (g : Γ) (p : MvPolynomial (Fin r × Fin r) ℤ) :
    onIntegers f (eval₂ (Int.castRingHom ℤ_[2]) (coordinates (τ g)) p) =
      eval₂ (Int.castRingHom ℂ) (coordinates (inComplex τ f g)) p := by
  rw [eval₂_comp_left,show (onIntegers f).comp (Int.castRingHom ℤ_[2]) = Int.castRingHom ℂ from Subsingleton.elim _ _]
  rfl

theorem agree_range (d : ℕ) : EquationsAgree τ d (Set.range (inComplex τ f)) := by
  intro p
  constructor
  · rintro h _ ⟨g,rfl⟩
    rw [← eval_inComplex,h g,map_zero]
  intro h g
  apply onIntegers_injective f
  rw [eval_inComplex,h _ (Set.mem_range_self g),map_zero]

theorem evaluation_field (d : ℕ) (g : Γ) :
    f ∘ toField ((coefficientAction τ d).row g) = evaluation d (inComplex τ f g) := by
  funext i
  change onIntegers f ((coefficientAction τ d).row g (column (Pi.single i 1))) = _
  rw [coefficient_row,Poly.decode_standard]
  change onIntegers f (eval _ (Poly.basis ℤ_[2] r d i).val) =
    eval _ (Poly.basis ℂ r d i).val
  rw [Poly.basis_val,Poly.basis_val,MvPolynomial.map_eval,map_monomial,map_one (onIntegers f)]
  rfl

end
end ZilberPink.DyadicOrbit.MatrixRows
