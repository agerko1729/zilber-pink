import ZilberPink.ABGMatrix
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Right translation on the full space of bounded-degree polynomials

Substitution gives a representation before imposing any
relations on the matrices. Its dimension is independent
of the group and of its matrix image.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open MvPolynomial

variable {Γ : Type} [Group Γ] {r d : ℕ}

abbrev Poly (K : Type) [CommRing K] (r d : ℕ) := restrictTotalDegree (Fin r × Fin r) K d

namespace Poly

variable {K : Type} [CommRing K] [IsDomain K] [Infinite K]

def applyAt (T : Matrix (Fin r) (Fin r) K) : Poly K r d →ₗ[K] K :=
  (aeval (coordinates T)).toLinearMap.comp (Poly K r d).subtype

theorem ext_eval {p q : Poly K r d} (he : ∀ T, applyAt T p = applyAt T q) : p = q := by
  refine Subtype.ext (MvPolynomial.funext fun x => ?_)
  exact he (fun i j => x (i,j))

private def substitution (T : Matrix (Fin r) (Fin r) K) (a : Fin r × Fin r) : MvPolynomial (Fin r × Fin r) K :=
  ∑ i, X (a.1,i) * C (T i a.2)

omit [Infinite K] [IsDomain K] in
private theorem preserves_degree {I : Type} (p : MvPolynomial I K) (s : I → MvPolynomial I K)
    (hs : ∀ j, (s j).totalDegree ≤ 1) : (aeval s p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq,totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hs i))

def translate (T : Matrix (Fin r) (Fin r) K) : Poly K r d →ₗ[K] Poly K r d :=
  ((aeval (substitution T)).toLinearMap.comp (Poly K r d).subtype).codRestrict _ fun p => by
    apply (mem_restrictTotalDegree _ _ _).mpr
    refine (preserves_degree p.val _ ?_).trans ((mem_restrictTotalDegree _ _ _).mp p.property)
    intro a
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X,totalDegree_C]

omit [Infinite K] in
theorem evaluate (T U : Matrix (Fin r) (Fin r) K) (p : Poly K r d) :
    applyAt T (translate U p) = applyAt (T*U) p := by
  change aeval _ (bind₁ _ p.val) = aeval (coordinates (T*U)) p.val
  rw [aeval_bind₁]
  have he : (fun i => aeval (coordinates T) (substitution U i)) = coordinates (T*U) := by
    ext i
    simp only [substitution,map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,coordinates,Matrix.mul_apply]
  rw [he]

theorem translate_one (p : Poly K r d) : translate 1 p = p :=
  ext_eval fun T => by rw [evaluate,mul_one]

theorem translate_mul (T U : Matrix (Fin r) (Fin r) K) (p : Poly K r d) :
    translate (T*U) p = translate T (translate U p) :=
  ext_eval fun B => by rw [evaluate,evaluate,evaluate,mul_assoc]

def representation (τ : Γ →* Matrix (Fin r) (Fin r) K) (d : ℕ) :
    Γ →* (Poly K r d ≃ₗ[K] Poly K r d) where
  toFun g := { translate (τ g) with
    invFun := translate (τ g⁻¹)
    left_inv := fun p => by change translate _ (translate _ p) = p; rw [← translate_mul,← map_mul,inv_mul_cancel,map_one,translate_one]
    right_inv := fun p => by change translate _ (translate _ p) = p; rw [← translate_mul,← map_mul,mul_inv_cancel,map_one,translate_one] }
  map_one' := LinearEquiv.ext fun p => by change translate (τ 1) p = p; rw [map_one,translate_one]
  map_mul' g h := LinearEquiv.ext fun p => by change translate (τ (g*h)) p = translate _ (translate _ p); rw [map_mul,translate_mul]

end Poly

end MatrixRows

end
end ZilberPink.DyadicOrbit
