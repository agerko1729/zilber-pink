import ZilberPink.YRClosure

/-!
# Polynomial closure of discrete additive periods

The integer grid is Zariski dense under any polynomial
matrix parametrization. Affine-linear unipotent
families are a special case.
-/

namespace ZilberPink.PairedFlags

open Coordinates Set MatrixWords

variable {r k : ℕ}

def integerGrid (k : ℕ) : Set (Vec k) := Set.pi univ fun _ => range (fun n : ℤ => (n : ℂ))

theorem affine_of_integerGrid (A : Vec k → Mat r) (P : Fin r × Fin r → MvPolynomial (Fin k) ℂ)
    (he : ∀ t i, MvPolynomial.eval t (P i) = A t i.1 i.2) {S : Set (Mat r)}
    (h : ∀ v ∈ integerGrid k, A v ∈ affine S) (t : Vec k) : A t ∈ affine S := by
  intro p hp
  have he' (v : Vec k) : MvPolynomial.eval v (MvPolynomial.bind₁ P p) = eval (A v) p :=
    (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) v P p).trans
      (congrArg (fun u => MvPolynomial.eval u p) (funext (he v)))
  have hi : (range (fun n : ℤ => (n : ℂ))).Infinite := infinite_range_of_injective Int.cast_injective
  have hq : MvPolynomial.bind₁ P p = 0 :=
    MvPolynomial.funext_set _ (fun _ => hi) fun v hv => by rw [he',h v hv _ hp,map_zero]
  rw [← he',hq,map_zero]

theorem affine_linear_of_integerGrid (A : Vec k →ₗ[ℂ] Mat r) (B : Mat r) {S : Set (Mat r)}
    (h : ∀ v ∈ integerGrid k, B + A v ∈ affine S) (t : Vec k) : B + A t ∈ affine S := by
  let P (i : Fin r × Fin r) := MvPolynomial.C (B i.1 i.2) +
    ∑ j : Fin k, MvPolynomial.X j * MvPolynomial.C (A (Pi.single j 1) i.1 i.2)
  refine affine_of_integerGrid (fun x => B + A x) P ?_ h t
  intro v i
  have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℂ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  change MvPolynomial.eval v (P i) = (B + A v) i.1 i.2
  conv_rhs => rw [hv, map_sum]
  simp only [P, map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
    Matrix.add_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]

end ZilberPink.PairedFlags
