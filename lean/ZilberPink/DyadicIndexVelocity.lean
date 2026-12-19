import ZilberPink.DyadicLieInvariants
import ZilberPink.ATTest

/-!
# The integral derivative of right translation

The same matrix of linear forms describes the derivative of the
coefficient action at the identity over both normed fields.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows.Poly

open Module MvPolynomial
noncomputable section

variable {K : Type} {r : ℕ} (d : ℕ)

abbrev Square (K : Type) (r : ℕ) := Matrix (Fin r) (Fin r) K

def operator [CommRing K] [IsDomain K] (B : Square K r) : Square K (width r d) := entry B

theorem operator_map {L : Type} [CommRing K] [IsDomain K] [CommRing L] [IsDomain L] (f : K →+* L)
    (B : Square K r) : (operator d B).map f = operator d (B.map f) :=
  Matrix.ext fun i j => map_entry B i j f

private theorem operator_apply [CommRing K] [IsDomain K] (B : Square K r) (i j : Fin (width r d)) :
    operator d B i j = (basis K r d).repr (translate B (basis K r d j)) i := by
  exact (coordinate_eq _ _).symm

theorem operator_one [CommRing K] [IsDomain K] [Infinite K] :
    operator d (1 : Square K r) = 1 := by
  ext i j
  simp [operator_apply,translate_one,Matrix.one_apply,Finsupp.single_apply,eq_comm]

theorem operator_mul [CommRing K] [IsDomain K] [Infinite K] (B C : Square K r) :
    operator d (B*C) = operator d B * operator d C := by
  ext i j
  let b := basis K r d
  rw [operator_apply,translate_mul,Matrix.mul_apply]
  conv_lhs => rw [← b.sum_repr (translate C (b j))]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,operator_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def partialCoeff (i j : Fin (width r d)) (k : Fin r × Fin r) : ℤ :=
  eval (coordinates (1 : Square ℤ r)) (pderiv k (universal i j))

def velocity (K : Type) [CommRing K] : Square K r →ₗ[K] Square K (width r d) where
  toFun X i j := ∑ k : Fin r × Fin r, (partialCoeff d i j k : K) * X k.1 k.2
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [mul_left_comm,Finset.mul_sum]

theorem velocity_cast [CommRing K] (X : Square ℤ r) :
    velocity d K (X.map (Int.castRingHom K)) = (velocity d ℤ X).map (Int.castRingHom K) := by
  ext i j
  change ∑ k, (partialCoeff d i j k : K) * (X k.1 k.2 : K) =
    ((∑ k, (partialCoeff d i j k : ℤ) * X k.1 k.2 : ℤ) : K)
  simp only [Int.cast_sum,Int.cast_mul]

private theorem eval_deriv [NontriviallyNormedField K] {I : Type} [Fintype I]
    (q : MvPolynomial I K) {f : K → I → K} {v : I → K}
    (hd : ∀ i, HasDerivAt (fun t => f t i) (v i) 0) :
    HasDerivAt (fun t => eval (f t) q) (Arithmetic.diffTest q (f 0) v) 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval_C,Arithmetic.diffTest_C]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,Arithmetic.diffTest_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X,Arithmetic.diffTest_mul,Arithmetic.diffTest_X]; exact hp.mul (hd i)

theorem deriv_operator [NontriviallyNormedField K] {B : K → Square K r} {X : Square K r}
    (h₀ : B 0 = 1) (hd : ∀ i j, HasDerivAt (fun t => B t i j) (X i j) 0) (i j : Fin (width r d)) :
    HasDerivAt (fun t => operator d (B t) i j) (velocity d K X i j) 0 := by
  let f := Int.castRingHom K
  have he : coordinates (1 : Square K r) = f ∘ coordinates (1 : Square ℤ r) := by
    change _ = coordinates (f.mapMatrix 1)
    rw [map_one]
  have h := eval_deriv (f := fun t => coordinates (B t)) (v := coordinates X)
    ((universal i j).map f) (fun k => hd k.1 k.2)
  simp only [Arithmetic.diffTest,h₀,pderiv_map,eval_map,he,← eval₂_comp] at h
  simp only [f,eval_universal] at h
  exact h

def velocityBound (r d : ℕ) : ℕ :=
  ∑ i : Fin (width r d), ∑ j : Fin (width r d), ∑ k, (partialCoeff d i j k).natAbs

theorem velocity_size (X : Square ℤ r) {H : ℕ} (hx : ∀ i j, (X i j).natAbs ≤ H) :
    ShortRows.size (fun j i => velocity d ℤ X i j) ≤ velocityBound r d * H := by
  change ∑ j, ∑ i, (∑ k, partialCoeff d i j k * X k.1 k.2).natAbs ≤ _
  rw [Finset.sum_comm]
  simp only [velocityBound,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hx _ _)

end
end ZilberPink.DyadicOrbit.MatrixRows.Poly
