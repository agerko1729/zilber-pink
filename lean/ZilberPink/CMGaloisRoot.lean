import ZilberPink.ComplexRational
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.Niven

/-!
# Integral minimal polynomials and automorphisms of the complex field
-/

namespace ZilberPink.Legendre.CM

open Polynomial
noncomputable section

theorem automorphism_of_integral_root {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (he : aeval y (minpoly ℤ x) = 0) : ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  have h : aeval y (minpoly ℚ x) = 0 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx,aeval_map_algebraMap]
  let K := algebraicClosure ℚ ℂ
  have hx' : IsIntegral ℚ x := hx.tower_top
  have hy' : IsIntegral ℚ y := hy.tower_top
  let u : K := ⟨x,mem_algebraicClosure_iff.mpr hx'.isAlgebraic⟩
  let v : K := ⟨y,mem_algebraicClosure_iff.mpr hy'.isAlgebraic⟩
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  have h' : IsConjRoot ℚ u v := (isConjRoot_algHom_iff K.val).mp (isConjRoot_of_aeval_eq_zero hx' h)
  obtain ⟨τ,hτ⟩ := h'.symm.exists_algEquiv
  obtain ⟨σ,hσ⟩ := extend_to_complex τ.toRingEquiv
  exact ⟨σ,(hσ u).trans (congrArg Subtype.val hτ)⟩

end
end ZilberPink.Legendre.CM
