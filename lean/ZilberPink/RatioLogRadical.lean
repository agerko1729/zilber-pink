import ZilberPink.RatioLogFormat

/-!
# Arithmetic size of summing two quadratic radicals
-/

namespace ZilberPink.RatioLog

open NumberField
open scoped NumberField
noncomputable section

open Polynomial IntermediateField

def radical (n : ℕ) := Complex.I*(Real.sqrt n:ℂ)

theorem radical_sq (n : ℕ) : radical n ^ 2 = -(n:ℂ) := by
  rw [radical,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simp

private theorem integral {K : Type} [Field K] {x : K} {n : ℕ} (h : x^2 = -(n:K)) : IsIntegral ℤ x := by
  refine ⟨X^2-C (-(n:ℤ)),monic_X_pow_sub_C _ (by decide),?_⟩
  simp [h]

def quad (n : ℕ) := ℚ⟮radical n⟯

instance (n : ℕ) : NumberField (quad n) := by
  have : FiniteDimensional ℚ (quad n) := adjoin.finiteDimensional (integral (radical_sq n)).tower_top
  exact NumberField.of_module_finite ℚ _

theorem degree_quad (n : ℕ) : Module.finrank ℚ (quad n) ≤ 2 := by
  let p : Polynomial ℚ := X^2-C (-(n:ℚ))
  have hp : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hx : aeval (radical n) p = 0 := by simp [p,radical_sq]
  rw [quad,adjoin.finrank (show IsIntegral ℚ (radical n) from ⟨p,hp,hx⟩)]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ _ hx) hp.ne_zero).trans
    ((natDegree_sub_le ..).trans (by simp))

private theorem radical_le {K : Type} [Field K] {x : K} {n : ℕ}
    (h : x^2 = -(n:K)) (σ : K →+* ℂ) : ‖σ x‖ ≤ (n:ℝ)+1 := by
  have hh := congrArg (fun a => ‖σ a‖) h
  simp only [map_pow,map_neg,map_natCast,norm_pow,norm_neg,Complex.norm_natCast] at hh
  nlinarith

def approximant (d e a n m : ℕ) := ((e:ℂ)*radical m - (a:ℂ)*d*radical n)/(2*a)

theorem bounded_approximant {d e a n m l : ℕ} (ha : 0 < a) (ha' : a ≤ n+1) (hm : m ≤ n)
    (hl : (d+e+2)*(n+1)^2 ≤ 2^l) : Bounded (approximant d e a n m) 4 l := by
  let F := quad n ⊔ quad m
  have : NumberField F := NumberField.of_module_finite ℚ F
  let x : F := ⟨radical n,(show quad n ≤ F from le_sup_left) (mem_adjoin_simple_self ℚ (radical n))⟩
  let y : F := ⟨radical m,(show quad m ≤ F from le_sup_right) (mem_adjoin_simple_self ℚ (radical m))⟩
  have hx : x^2 = -(n:F) := Subtype.ext (radical_sq n)
  have hy : y^2 = -(m:F) := Subtype.ext (radical_sq m)
  let z := (e:F)*y-(a:F)*d*x
  have hdeg : Module.finrank ℚ F ≤ 4 :=
    (finrank_sup_le _ _).trans (Nat.mul_le_mul (degree_quad _) (degree_quad _))
  refine ⟨F,inferInstance,z/(2*a),rfl,hdeg,2*a,by omega,?_,?_⟩
  · refine le_trans ?_ hl
    gcongr
    · omega
    exact ha'.trans (by nlinarith)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by exact_mod_cast (show 2*a ≠ 0 by omega))]
  have hp (i : ℕ) : IsIntegral ℤ (i:F) := (integralClosure ℤ F).natCast_mem _
  refine ⟨((hp e).mul (integral hy)).sub (((hp a).mul (hp d)).mul (integral hx)),fun σ => ?_⟩
  have hh : (e:ℝ)*((m:ℝ)+1) + (a:ℝ)*d*((n:ℝ)+1) ≤ 2^l := by
    exact_mod_cast (show e*(m+1)+a*d*(n+1) ≤ 2^l from le_trans (calc
      _ ≤ e*(n+1)^2 + (n+1)*d*(n+1) := by gcongr; nlinarith
      _ ≤ (d+e+2)*(n+1)^2 := by nlinarith) hl)
  unfold z
  rw [map_sub]
  refine (norm_sub_le ..).trans (le_trans ?_ hh)
  simp only [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact add_le_add (mul_le_mul_of_nonneg_left (radical_le hy σ) (by positivity))
    (mul_le_mul_of_nonneg_left (radical_le hx σ) (by positivity))

end
end ZilberPink.RatioLog
