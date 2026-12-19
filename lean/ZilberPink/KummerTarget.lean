import ZilberPink.KummerRounding
import ZilberPink.KummerEisenstein

/-!
# A monic target with a prescribed complex root

Only its lower coefficients are approximated in
the basis of coprime multiples. The result has
a prescribed Eisenstein congruence.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

def quad (t : ℂ) : Polynomial ℝ := X^2 + (C (-2*t.re)*X + C (‖t‖^2))

abbrev lifted (p : Polynomial ℝ) := p.map (algebraMap ℝ ℂ)

theorem quad_degree (t : ℂ) : (quad t).natDegree ≤ 2 := by
  unfold quad
  compute_degree!

theorem quad_eval (t : ℂ) : (lifted (quad t)).eval t = 0 := by
  simp only [lifted,quad,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply,pow_two] <;> ring

theorem quad_second (t : ℂ) : (lifted (quad t)).derivative.derivative.eval t = 2 := by
  simp [lifted,quad,pow_two,derivative_mul]
  ring

variable {t : ℂ} {m : ℕ} {f g : Polynomial ℤ}

theorem exists_perturbation (hc : IsCoprime (realPoly f) (realPoly g)) (hg : g.natDegree ≠ 0)
    (hm : f.natDegree + g.natDegree ≤ m) (B : ℝ) :
    ∃ (q : Polynomial ℤ) (a b : Polynomial ℂ), q.natDegree < m+2 ∧
      a.natDegree + f.natDegree < m+2 ∧ b.natDegree + g.natDegree < m+2 ∧
      (∀ i, ‖a.coeff i‖ ≤ 4) ∧ (∀ i, ‖b.coeff i‖ ≤ 4) ∧
      poly (perturbed (m+2) q) = lifted (quad t) * X^m + (a*poly f + b*poly g) - C (B:ℂ) * lifted (quad t) := by
  let v := C (-2*t.re)*X + C (‖t‖^2)
  let p := C (1/4:ℝ) * (v*X^m - C B * quad t - C 2)
  have hv : v.natDegree ≤ 1 := by unfold v; compute_degree!
  have hp : p.natDegree < m+2 := by
    have h₀ : (v*X^m).natDegree ≤ 1 + m := natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have h₁ := (natDegree_C_mul_le B (quad t)).trans (quad_degree t)
    refine (natDegree_C_mul_le _ _).trans_lt ((natDegree_sub_le _ _).trans_lt (max_lt ?_ (by simp)))
    exact (natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega))
  obtain ⟨q,a,b,hq,ha,hb,ha',hb',he⟩ := exists_integral_combination hc hg (by omega) hp
  let W := fun a : Polynomial ℝ => C (4:ℂ) * lifted a
  have hd (a : Polynomial ℝ) : (W a).natDegree ≤ a.natDegree := (natDegree_C_mul_le _ _).trans natDegree_map_le
  have hh (a : Polynomial ℝ) (h : ∀ i, |a.coeff i| ≤ 1) (i : ℕ) : ‖(W a).coeff i‖ ≤ 4 := by
    rw [show W a = C (4:ℂ)*lifted a from rfl,coeff_C_mul,coeff_map,norm_mul]
    change ‖(4:ℂ)‖ * ‖(a.coeff i:ℂ)‖ ≤ 4
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith [h i]
  refine ⟨q,W a,W b,hq,(Nat.add_le_add_right (hd a) _).trans_lt ha,
    (Nat.add_le_add_right (hd b) _).trans_lt hb,hh a ha',hh b hb',?_⟩
  have hc' : C (4:ℝ)*p = v*X^m - C B * quad t - C 2 := by
    unfold p
    rw [← mul_assoc,← C_mul]
    norm_num
  have hreal : realPoly (perturbed (m+2) q) = quad t * X^m + (C 4*a*realPoly f + C 4*b*realPoly g) - C B * quad t := by
    simp only [realPoly,perturbed,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
      Polynomial.map_X,show Int.castRingHom ℝ 2 = 2 by norm_num,show Int.castRingHom ℝ 4 = 4 by norm_num]
    change X^(m+2) + (C 2 + C 4 * realPoly q) = _
    rw [he,mul_add,mul_add,hc',show quad t = X^2+v from rfl,pow_add]
    unfold realPoly
    ring
  have h' := congrArg lifted hreal
  simpa only [lifted,W,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,show algebraMap ℝ ℂ 4 = 4 by norm_num,realPoly_map] using h'

end
end ZilberPink.Precision.LineApprox
