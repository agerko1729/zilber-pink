import ZilberPink.ABIExpression
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrix operations in the ring of low rational germs
-/

namespace ZilberPink.Precision.JetFamily.Expr

open Filter Coordinates MvPolynomial

variable {β J : Type} {n k : ℕ} {l : Filter ℕ} {u : ℕ → ℕ} {a : β → ℕ}
    {x : β → ℂ → Vec n} {T : β → ℂ → J → ℂ}
    {A B : β → ℂ → Matrix (Fin k) (Fin k) ℂ} (hu : Tendsto u l atTop)

include hu

theorem det (hA : ∀ i j, Expr l u a x T (fun b t => A b t i j)) :
    Expr l u a x T (fun b t => (A b t).det) := by
  simp_rw [Matrix.det_apply']
  apply sum hu Finset.univ
  intro σ
  have h := prod hu Finset.univ (fun i => hA (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using h
  simpa [he] using h.neg hu

theorem mat_inv (hA : ∀ i j, Expr l u a x T (fun b t => A b t i j))
    (hd : ∀ b, (A b 0).det ≠ 0) (i j : Fin k) : Expr l u a x T (fun b t => (A b t)⁻¹ i j) := by
  have h : Expr l u a x T (fun b t => (A b t).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    apply det hu
    intro p q
    simp_rw [Matrix.updateRow_apply]
    split
    · simp only [Pi.single_apply]
      split
      · exact const hu isAlgebraic_one
      · exact const hu isAlgebraic_zero
    · exact hA p q
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((det hu hA).inv hd).mul h

theorem mat_mul (hA : ∀ i j, Expr l u a x T (fun b t => A b t i j))
    (hB : ∀ i j, Expr l u a x T (fun b t => B b t i j)) (i j : Fin k) :
    Expr l u a x T (fun b t => (A b t * B b t) i j) :=
  sum hu Finset.univ (fun p => (hA i p).mul (hB p j))

theorem mat_mulVec {m : ℕ} {M : β → ℂ → Matrix (Fin m) (Fin k) ℂ} {v : β → ℂ → Vec k}
    (hM : ∀ i j, Expr l u a x T (fun b t => M b t i j))
    (hv : ∀ i, Expr l u a x T (fun b t => v b t i)) (i : Fin m) :
    Expr l u a x T (fun b t => (M b t).mulVec (v b t) i) :=
  sum hu Finset.univ (fun p => (hM i p).mul (hv p))

end ZilberPink.Precision.JetFamily.Expr
