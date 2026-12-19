import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Evaluation and change of coefficients in a bivariate equation
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Bivariate
variable {R S : Type} [CommRing R] [CommRing S]

abbrev BiPoly (R : Type) [CommRing R] := Polynomial (Polynomial R)
abbrev biMap (φ : R →+* S) : BiPoly R →+* BiPoly S := mapRingHom (mapRingHom φ)
abbrev slice (t : R) : BiPoly R →+* Polynomial R := mapRingHom (evalRingHom t)

theorem swap_map (φ : R →+* S) (p : BiPoly R) : swap (biMap φ p) = biMap φ (swap p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq]
    | monomial m x => simp only [biMap,coe_mapRingHom,map_monomial,swap_monomial_monomial]

theorem slice_swap (t : R) (p : BiPoly R) : slice t p = (swap p).eval (C t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,eval_add,hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,eval_add,hp,hq]
    | monomial m x =>
      simp only [slice,coe_mapRingHom,map_monomial,swap_monomial_monomial,eval_monomial]
      change monomial n ((monomial m x).eval t) = monomial n x * C t ^ m
      rw [eval_monomial,← C_pow,monomial_mul_C]

theorem slice_map (φ : R →+* S) (t : R) (p : BiPoly R) :
    slice (φ t) (biMap φ p) = (slice t p).map φ := by
  rw [slice_swap,swap_map,slice_swap]
  change ((swap p).map (mapRingHom φ)).eval (C (φ t)) = mapRingHom φ ((swap p).eval (C t))
  rw [eval_map,← show mapRingHom φ (C t) = C (φ t) from map_C _,eval₂_at_apply]

end
end ZilberPink.BoxHilbert
