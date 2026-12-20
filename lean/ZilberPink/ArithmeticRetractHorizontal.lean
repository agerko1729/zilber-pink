import ZilberPink.ACXRealization
import ZilberPink.LieDescentEquation

/-!
# Rectangular horizontal maps and their arithmetic conjugates
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Coordinates
open scoped Matrix.Norms.Frobenius
noncomputable section

abbrev Rect (r s : ℕ) := Matrix (Fin r) (Fin s) ℂ

variable {r s u : ℕ} {P : Finset ℂ} {z : ℂ}
    {A : ℂ → Mat u} {B : ℂ → Mat s} {C : ℂ → Mat r}
    {F : ℂ → Rect r s} {G : ℂ → Rect s u} {T : Rect r s} {U : Rect s u}

theorem derivative_entry (h : HasDerivAt F T z) (i j) : HasDerivAt (fun t => F t i j) (T i j) z :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h

theorem derivative (h : ∀ i j, HasDerivAt (fun t => F t i j) (T i j) z) : HasDerivAt F T z := by
  let p : (Fin r × Fin s → ℂ) →ₗ[ℂ] Rect r s :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : HasDerivAt (fun t (k : Fin r × Fin s) => F t k.1 k.2) (fun k => T k.1 k.2) z :=
    hasDerivAt_pi.mpr fun k => h k.1 k.2
  exact p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ he

theorem derivative_mul (h : HasDerivAt F T z) (k : HasDerivAt G U z) :
    HasDerivAt (fun t => F t * G t) (T * G z + F z * U) z := by
  apply derivative
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (derivative_entry h i l).fun_mul (derivative_entry k l j)

theorem comp (h : Horizontal P B C F) (k : Horizontal P A B G) :
    Horizontal P A C (fun t => F t * G t) := by
  intro t ht
  apply (derivative_mul (h t ht) (k t ht)).congr_deriv
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

def acted (σ : ArithmeticAut) (K : ℂ → Rect r s) (z : ℂ) : Rect r s := (K (σ.symm z)).map σ.toRingHom

theorem horizontal_acted (h : Horizontal P B C F) (hf : Regular P F)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Horizontal P (conjugate σ B) (conjugate σ C) (acted σ F) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
  obtain ⟨N,q,hq⟩ := hf
  let b := polePolynomial P ^ N
  have he (x : ℂ) : b.eval x = poles P x ^ N := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  have hb : b.eval z ≠ 0 := by rw [he]; exact pow_ne_zero _ ((poles_ne_zero P z).mpr hz)
  simp only [conjugate_apply,acted,σ.symm_apply_apply]
  apply derivative
  intro i j
  have ha (t) (ht : t ∉ P) : F t i j = (q i j).eval t / b.eval t := by rw [he,hq t ht]
  apply (conjugate_derivative hp σ (f := fun t => F t i j) ha hz hb (derivative_entry (h z hz) i j)).congr_deriv
  simp only [Matrix.sub_apply,Matrix.mul_apply,map_sub,map_sum,map_mul]
  rfl

end
end ZilberPink.Fuchsian.Retract
