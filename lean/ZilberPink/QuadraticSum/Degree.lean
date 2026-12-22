import ZilberPink.QuadraticSum.Count
import ZilberPink.CMIndexClasses
import ZilberPink.PointBounds.Conjugates
import ZilberPink.QuadraticSum.Forms
import ZilberPink.QuadraticSum.Lower

/-!
# Degree and the number of primitive classes
-/

namespace ZilberPink.Legendre.CM

open Delta Set ConjugateCount Precision.LineApprox NumberField
open scoped UpperHalfPlane NumberField
noncomputable section

theorem ncard_primitive (m : ℕ) :
    (J '' primitivePoints m).ncard = (singularValues m).ncard := by
  let f := fun z : ℂ => z+768
  have he : f '' J '' primitivePoints m = singularValues m := image_image _ _ _
  rw [←he,ncard_image_of_injective _ (show Function.Injective f from fun _ _ h => add_right_cancel h)]

end
end ZilberPink.Legendre.CM

/-!
# Field degree of a singular modulus

A lower bound on the total Jacobi divisor weight and an upper
bound per primitive form class compare the absolute degree
with the square root of the discriminant. The constant is
ineffective and we lose an arbitrary positive power.
-/

namespace ZilberPink.Legendre.CM

open QuadraticSum Delta Set ConjugateCount
noncomputable section

private theorem mass_cancel {m N d A B u e : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hA : 0 ≤ A) (hlo : N ≤ A*m^e*u) (hhi : u ≤ B*m^e*d*(N/Real.sqrt m)) :
    m^(1/2-(e+e)) ≤ A*B*d := by
  rw [Real.rpow_sub hm,Real.rpow_add hm,←Real.sqrt_eq_rpow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hN
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hm)).mp
  calc
    _ ≤ A*m^e*(B*m^e*d*(N/Real.sqrt m)) := hlo.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
    _ = _ := by ring

private theorem weight_upper (m n : ℕ) : (∑ d ∈ n.divisors, chi m d) ≤ n.divisors.card := by
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) :=
      Finset.sum_le_sum fun d _ => (le_abs_self _).trans (chi_abs_le m d)
    _ = _ := by simp

/-- A uniform lower bound on the degree over the rationals.
The discriminant is that of the order, with no primitivity
condition on its associated character. -/
theorem degree_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ exceptional,
      (discIndex x:ℝ)^(1/2-ε) ≤ C*(minpoly ℚ (jInvariant x)).natDegree := by
  let e := min (ε/2) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  obtain ⟨k,A,hA,h⟩ := large_sum_at e he (min_le_right ..)
  obtain ⟨B,hB,h'⟩ := represented_mass k e he
  refine ⟨A*B,by positivity,fun x hx => ?_⟩
  let m := discIndex x
  obtain ⟨a,b,c,hc,_⟩ := (mem_discIndex hx).2
  have hm : 0 < m := hc.m_pos
  have hmod : ∃ t : ℤ, 4 ∣ t^2+(m:ℤ) := ⟨b,a*c,by unfold m;linear_combination -hc.discr⟩
  obtain ⟨N,hN₁,hN',hl⟩ := h hm
  have hN : m^2 ≤ N := (Nat.pow_le_pow_left (by omega : m ≤ 8*m) 2).trans hN₁
  have hw (n : ℕ) : conv 1 (chi m) n = ∑ d ∈ n.divisors, chi m d := by
    simp only [conv,Pi.one_apply,one_mul]
    exact Nat.sum_divisorsAntidiagonal' (fun _ i => chi m i)
  simp only [hw] at hl
  have hp := h' m N (fun n => ∑ d ∈ n.divisors, chi m d) hm hN hN'
    (fun n _ => weight_upper m n) (fun n hn he => form_decomposition hmod hn he)
  rw [ncard_primitive,←degree_jInvariant hx] at hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he' : e ≤ ε/2 := min_le_left ..
  refine (Real.rpow_le_rpow_of_exponent_le hm'
    (show 1/2-ε ≤ 1/2-(e+e) by linarith)).trans ?_
  exact mass_cancel (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr ((pow_pos hm 2).trans_le hN))
    hA.le hl hp

theorem discriminant_power : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ exceptional,
    (discIndex x:ℝ) ≤ C*((minpoly ℚ (jInvariant x)).natDegree:ℝ)^4 := by
  obtain ⟨C,hC,h⟩ := degree_lower (1/4) (by norm_num)
  refine ⟨(C+1)^4,by positivity,fun x hx => ?_⟩
  have hd := (h x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hm : 0 ≤ (discIndex x:ℝ) := by positivity
  have he := pow_le_pow_left₀ (Real.rpow_nonneg hm _) hd 4
  rw [←Real.rpow_mul_natCast hm,mul_pow] at he
  norm_num at he
  exact he

end
end ZilberPink.Legendre.CM
