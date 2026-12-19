import ZilberPink.DiskObstructionCoefficients
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Elimination of the first variable

The resultant has fixed input degrees even where the degree drops on specialization.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation
variable {n : ℕ}

def poly (f : ZPoly (n+1)) : Polynomial (ZPoly n) := MvPolynomial.finSuccEquiv ℤ n f

theorem poly_degree (f : ZPoly (n+1)) : (poly f).natDegree ≤ f.totalDegree := by
  rw [poly, MvPolynomial.natDegree_finSuccEquiv]
  exact MvPolynomial.degreeOf_le_totalDegree _ _

theorem poly_coeff_degree (f : ZPoly (n+1)) (i : ℕ) : ((poly f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases h : (poly f).coeff i = 0
  · simp [h]
  exact (Nat.le_add_right ..).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ h)

theorem cast_poly_coeff (f : ZPoly (n+1)) (i : ℕ) :
    cast n ((poly f).coeff i) = (MvPolynomial.finSuccEquiv ℂ n (cast (n+1) f)).coeff i := by
  ext e
  rw [cast_coeff,poly,MvPolynomial.finSuccEquiv_coeff_coeff,MvPolynomial.finSuccEquiv_coeff_coeff,cast_coeff]

theorem poly_map (f : ZPoly (n+1)) (x : Vec n) :
    (poly f).map ((MvPolynomial.eval x).comp (cast n)) = specializeHead (cast (n+1) f) x := by
  ext i
  rw [coeff_map,RingHom.comp_apply,cast_poly_coeff,coeff_eval]

def res (f : ZPoly (n+1)) : ZPoly n :=
  (poly f).resultant (poly f).derivative (poly f).natDegree ((poly f).natDegree - 1)

private theorem degree_deriv {K : Type*} [Field K] [CharZero K] (p : Polynomial K) (hp : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 :=
  natDegree_eq_of_degree_eq_some (degree_derivative_eq p hp)

theorem nonzero_res {f : ZPoly (n+1)} (hf : Irreducible f) (hs : 0 < (poly f).natDegree) : res f ≠ 0 := by
  let K := FractionRing (ZPoly n)
  let φ := algebraMap (ZPoly n) K
  let p := (poly f).map φ
  have hi : Irreducible (poly f) := (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℤ n)).mpr hf
  have hd : p.natDegree = (poly f).natDegree := natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  have hp : Irreducible p := (hi.isPrimitive hs.ne').irreducible_iff_irreducible_map_fraction_map.mp hi
  have he : p.resultant p.derivative = φ (res f) := by
    rw [degree_deriv p (hd.symm ▸ hs),hd]
    unfold p res
    rw [derivative_map,resultant_map_map]
  intro h
  exact resultant_ne_zero p p.derivative hp.separable (by rw [he,h,map_zero])

private theorem drop {p : Polynomial ℂ} {s : ℕ} (hs : p.natDegree < s) :
    p.resultant p.derivative s (s-1) = 0 := by
  by_cases h : s = 1
  · rw [derivative_of_natDegree_zero (by omega),h]
    simp
  exact resultant_eq_zero_of_lt_lt _ _ _ _ hs ((natDegree_derivative_le p).trans_lt (by omega))

theorem eval_res (f : ZPoly (n+1)) (hs : 0 < (poly f).natDegree) (x : Vec n) (z : ℂ) :
    let q := (specializeHead (cast (n+1) f) x).taylor z
    MvPolynomial.eval x (cast n (res f)) =
      q.resultant q.derivative (poly f).natDegree ((poly f).natDegree-1) := by
  let p := specializeHead (cast (n+1) f) x
  change ((MvPolynomial.eval x).comp (cast n)) (res f) = _
  rw [res,← resultant_map_map,← derivative_map,poly_map]
  change p.resultant p.derivative _ _ = (p.taylor z).resultant (p.taylor z).derivative _ _
  have hd : p.natDegree ≤ (poly f).natDegree := by
    unfold p
    rw [← poly_map]
    exact natDegree_map_le
  rcases hd.lt_or_eq with hd|hd
  · rw [drop hd,drop (by rwa [natDegree_taylor])]
  have ht : (p.taylor z).derivative = p.derivative.taylor z := by
    simp [taylor_apply,derivative_comp]
  rw [ht,← hd,← degree_deriv p (hd.symm ▸ hs)]
  simpa only [natDegree_taylor] using (resultant_taylor p p.derivative z).symm

end
end ZilberPink.Precision.DiskObstruction
