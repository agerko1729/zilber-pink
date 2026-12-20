import ZilberPink.ArithmeticRetractHorizontal
import ZilberPink.MovingPuncturesDifferential

/-! Conjugating an algebraic horizontal map between systems of distinct ranks moves the punctures. -/

namespace ZilberPink.Fuchsian.Retract

open Matrix Coordinates
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {B : ℂ → Mat s} {C : ℂ → Mat r} {F : ℂ → Rect r s}

theorem horizontal_moving_acted (h : Horizontal P B C F) (hf : Regular P F)
    (σ : ArithmeticAut) :
    Horizontal (P.image σ) (conjugate σ B) (conjugate σ C) (acted σ F) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := fun h => ht (Finset.mem_image_of_mem _ h)
  obtain ⟨N,q,hq⟩ := hf
  let b := polePolynomial P ^ N
  have he (x : ℂ) : b.eval x = poles P x ^ N := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  have hb : b.eval z ≠ 0 := by rw [he]; exact pow_ne_zero _ ((poles_ne_zero P z).mpr hz)
  simp only [conjugate_apply,acted,σ.symm_apply_apply]
  apply derivative
  intro i j
  have ha (t) (ht : t ∉ P) : F t i j = (q i j).eval t / b.eval t := by rw [he,hq t ht]
  apply (conjugate_derivative_moving σ (f := fun t => F t i j) ha hz hb (derivative_entry (h z hz) i j)).congr_deriv
  simp only [Matrix.sub_apply,Matrix.mul_apply,map_sub,map_sum,map_mul]
  rfl

end
end ZilberPink.Fuchsian.Retract
