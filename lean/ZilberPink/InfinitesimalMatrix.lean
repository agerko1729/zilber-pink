import ZilberPink.InfinitesimalDegrees

/-!
# An explicit finite matrix for the marked infinitesimal equation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open PlaneFlag
variable {P : Finset ℂ} {d : Fin r → ℤ} {N M Q R : PolMat r} {t : ℂ}

abbrev Rows (d : Fin r → ℤ) (m : ℤ) := Columns d (2*m-1) ⊕ (Fin r × Fin r)

def record (d : Fin r → ℤ) (m : ℤ) (Q : PolMat r) (E : Mat r) : Rows d m → ℂ :=
  Sum.elim (coefficients d (2*m-1) Q) fun s => E s.1 s.2

theorem record_injective {m : ℤ} {E H : Mat r} (hq : Profile d (2*m-1) Q) (hk : Profile d (2*m-1) R)
    (h : record d m Q E = record d m R H) : Q = R ∧ E = H := by
  have he : coefficients d (2*m-1) Q = coefficients d (2*m-1) R := funext fun i => congrFun h (.inl i)
  exact ⟨by rw [← hq.assemble_coefficients,he,hk.assemble_coefficients],
    Matrix.ext fun i j => congrFun h (.inr (i,j))⟩

private theorem operator_add (P : Finset ℂ) (N Q R : PolMat r) :
    operator P N (Q+R) = operator P N Q + operator P N R := by
  have hd : derivative (Q+R) = derivative Q + derivative R := Matrix.ext fun _ _ => map_add Polynomial.derivative _ _
  simp only [operator,hd,smul_add,add_mul,mul_add]
  abel

private theorem operator_smul (P : Finset ℂ) (N Q : PolMat r) (c : ℂ) :
    operator P N (c • Q) = c • operator P N Q := by
  have hd : derivative (c • Q) = c • derivative Q := Matrix.ext fun _ _ => map_smul Polynomial.derivative _ _
  simp only [operator,hd,smul_mul_assoc,mul_smul_comm,smul_sub]
  rw [smul_comm (polePolynomial P) c,smul_comm (polePolynomial P).derivative c]

def recorded (P : Finset ℂ) (d : Fin r → ℤ) (N : PolMat r) (x : ℂ) :
    PolMat r →ₗ[ℂ] (Rows d P.card → ℂ) where
  toFun Q := record d P.card (operator P N Q) (evaluate Q x)
  map_add' Q R := by
    rw [operator_add]
    funext i
    cases i with
    | inl j => exact Polynomial.coeff_add _ _ _
    | inr j => exact Polynomial.eval_add
  map_smul' c Q := by
    rw [operator_smul]
    funext i
    cases i with
    | inl j => exact Polynomial.coeff_smul c _ _
    | inr j => exact Polynomial.eval_smul ..

def testMatrix (P : Finset ℂ) (d : Fin r → ℤ) (N : PolMat r) (x : ℂ) :=
  LinearMap.toMatrix' ((recorded P d N x).comp (assemble d P.card))

theorem testMatrix_apply (u : Columns d P.card → ℂ) (N : PolMat r) (x : ℂ) :
    (testMatrix P d N x).mulVec u =
      record d P.card (operator P N (assemble d P.card u)) (evaluate (assemble d P.card u) x) := by
  rw [testMatrix,LinearMap.toMatrix'_mulVec]
  rfl

end Infinitesimal
end
end ZilberPink.Fuchsian
