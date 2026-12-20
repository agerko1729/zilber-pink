import ZilberPink.YRMoving

/-!
# The skew part of the centralizer in an adjoint representation

A commuting operator satisfies ad(Cx) = C ad(x).
If it is skew for a nondegenerate invariant bilinear form,
then this product is both symmetric and skew for the form.
Injectivity of the adjoint action forces C to vanish.
-/

namespace ZilberPink.Arithmetic

variable {s : ℕ} {K : Type*} [Field K] [CharZero K] (ad : (Fin s → K) →ₗ[K] Square K s)
    (ha : ∀ x y, (ad x).mulVec y = -(ad y).mulVec x)

omit [CharZero K] in
include ha in
theorem centralizer_adjoint {C : Square K s} (hc : ∀ x, Commute C (ad x)) (x : Fin s → K) :
    ad (C.mulVec x) = C * ad x := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [ha,Matrix.mulVec_mulVec,← (hc y).eq,← Matrix.mulVec_mulVec,← Matrix.mulVec_neg,← ha,Matrix.mulVec_mulVec]

include ha in
theorem skew_adjoint_centralizer {P C : Square K s} (hp : IsUnit P.det)
    (hinj : Function.Injective ad) (hd : ∀ x, (ad x).transpose * P = -(P * ad x))
    (hc : ∀ x, Commute C (ad x)) (hC : C.transpose * P = -(P * C)) : C = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [Matrix.zero_mulVec]
  apply hinj
  rw [map_zero]
  have h : (ad (C.mulVec x)).transpose * P = P * ad (C.mulVec x) := by
    rw [centralizer_adjoint ad ha hc,Matrix.transpose_mul,mul_assoc,hC,mul_neg,← mul_assoc,hd,
      neg_mul,neg_neg,mul_assoc,(hc x).eq]
  have he : P * ad (C.mulVec x) = 0 := by
    have hh := h.symm.trans (hd (C.mulVec x))
    ext i j
    have ht := congrArg (fun A : Square K s => A i j) hh
    have hv : 2 * (P * ad (C.mulVec x)) i j = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr ht
    exact (mul_eq_zero.mp hv).resolve_left two_ne_zero
  have ht := congrArg (P⁻¹ * ·) he
  simpa only [← mul_assoc,P.nonsing_inv_mul hp,one_mul,mul_zero] using ht

end ZilberPink.Arithmetic

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
    {K : Type*} [Field K] [CharZero K]

theorem adjoint_antisymmetric (x y : Fin D.s → K) :
    (D.E.adjointMap K x).mulVec y = -(D.E.adjointMap K y).mulVec x := by
  rw [D.E.adjoint_mulVec,D.E.adjoint_mulVec]
  apply (D.E.left_asMatrix K).injective
  rw [map_neg,D.moving_br_matrix,D.moving_br_matrix,neg_sub]

theorem skew_centralizer {P C : Square K D.s} (hp : IsUnit P.det)
    (hd : ∀ x, (D.E.adjointMap K x).transpose * P = -(P * D.E.adjointMap K x))
    (hc : ∀ x, Commute C (D.E.adjointMap K x)) (hC : C.transpose * P = -(P * C)) : C = 0 :=
  skew_adjoint_centralizer _ D.adjoint_antisymmetric hp (D.adjointMap_injective K) hd hc hC

end ZilberPink.Coordinates.Variation.MonodromySplit
