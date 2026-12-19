import ZilberPink.RamifiedPlane
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Reducing a norm polynomial along a fiber equation

A fiber equation q makes the plane polynomial
divisible by the projection variable. Factoring
out that variable extracts the signed constant
coefficient of the projection polynomial.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

variable {R : Type} [CommRing R] [IsDomain R]
    {f q : Polynomial R} {F G : Polynomial (Polynomial R)}

omit [IsDomain R] in
private theorem normPoly_dvd (hd : F.natDegree = G.natDegree)
    (he : F.map (Ideal.Quotient.mk (Ideal.span {q})) = G.map (Ideal.Quotient.mk (Ideal.span {q}))) :
    q ∣ normPoly f F - normPoly f G := by
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  unfold normPoly
  rw [← resultant_map_map,← resultant_map_map,he,hd]

def signCoeff (f : Polynomial R) := (-1)^f.natDegree * f.coeff 0

private theorem normPoly_X (h : G ≠ 0) : normPoly f (X*G) = C (signCoeff f)*normPoly f G := by
  unfold normPoly
  rw [natDegree_mul X_ne_zero h,resultant_mul_right _ _ _ _ natDegree_map_le]
  congr 1
  rw [natDegree_X,← pow_one (X : Polynomial (Polynomial R)),
    resultant_X_pow_right _ _ _ natDegree_map_le,mul_one,pow_one,coeff_map]
  simp only [signCoeff,map_mul,map_pow,map_neg,map_one]

omit [IsDomain R] in
private theorem mod_eq {f g : Polynomial R} (hq : q.Monic) (h : q ∣ f-g) : f %ₘ q = g %ₘ q := by
  have hh := (modByMonic_eq_zero_iff_dvd hq).mpr h
  rw [← modByMonicHom_apply,map_sub,sub_eq_zero] at hh
  exact hh

theorem normPoly_mod (hq : q.Monic) (hg : G ≠ 0) {v : Polynomial R} (he : F = X*G + C (q*v)) :
    normPoly f F %ₘ q = C (signCoeff f) * (normPoly f G %ₘ q) := by
  have hd : F.natDegree = (X*G).natDegree := by
    rw [he,natDegree_add_eq_left_of_natDegree_lt]
    rw [natDegree_C,natDegree_mul X_ne_zero hg,natDegree_X]
    omega
  let φ := Ideal.Quotient.mk (Ideal.span {q})
  have hz : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm : F.map φ = (X*G).map φ := by
    rw [he,Polynomial.map_add,Polynomial.map_C,map_mul,hz,zero_mul,C_0,add_zero]
  rw [mod_eq hq (normPoly_dvd (f:=f) hd hm),normPoly_X hg,← smul_eq_C_mul,← modByMonicHom_apply,
    map_smul,smul_eq_C_mul]
  rfl

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
