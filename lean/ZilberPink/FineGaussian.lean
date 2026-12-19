import ZilberPink.ZLHeight

/-!
# Dyadic approximation in the Gaussian number field
-/

namespace ZilberPink.Precision.Gaussian

open Separation
noncomputable section

def field : CoeffField := IntermediateField.adjoin ℚ {Complex.I}

theorem integralI : IsIntegral ℚ Complex.I := by
  apply IsIntegral.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isIntegral_one.neg

instance : NumberField field := by
  have : FiniteDimensional ℚ field := IntermediateField.finiteDimensional_adjoin (by simpa using integralI)
  exact NumberField.of_module_finite ℚ field

theorem clearI : Clear field 1 0 Complex.I := by
  let i : field := ⟨Complex.I,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hi : i^2 = -1 := Subtype.ext Complex.I_sq
  refine ⟨i,rfl,?_,fun σ => ?_⟩
  · rw [Nat.cast_one,one_mul]
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hi]
    exact isIntegral_one.neg
  have h := congrArg (fun t => ‖σ t‖) hi
  simp only [map_pow,map_neg,map_one,norm_pow,norm_neg,norm_one,pow_zero] at h ⊢
  nlinarith [norm_nonneg (σ i)]

def rounded (m : ℕ) (x : ℝ) := (⌊x*(2:ℝ)^m⌋ : ℤ) / (2:ℝ)^m

theorem rounded_error (m : ℕ) (x : ℝ) : |x - rounded m x| ≤ 1/(2:ℝ)^m := by
  have ht : 0 < (2:ℝ)^m := by positivity
  have h := Int.floor_le (x*2^m)
  have h' := Int.lt_floor_add_one (x*2^m)
  unfold rounded
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ ht).mpr h)),le_div_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne']
  linarith

theorem rounded_clear (m : ℕ) (x : ℝ) (h : |x|+1 ≤ (2:ℝ)^m) : Clear field (2^m) m (rounded m x) := by
  let n := ⌊x*(2:ℝ)^m⌋
  let w : field := n/(2:field)^m
  have he (σ : field →+* ℂ) : σ w = (rounded m x : ℂ) := by
    simp [w,n,rounded,map_ofNat]
  refine ⟨w,he (algebraMap field ℂ),?_,fun σ => ?_⟩
  · rw [Nat.cast_pow,Nat.cast_ofNat,show w = _ from rfl,mul_div_cancel₀ _ (by norm_num)]
    simpa using isIntegral_algebraMap (A := field) (x := n)
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have ht : 1/(2:ℝ)^m ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have he := rounded_error m x
  rw [abs_sub_comm] at he
  linarith [abs_sub_abs_le_abs_sub (rounded m x) x]

def approx (m : ℕ) (z : ℂ) := (rounded m z.re:ℂ) + (rounded m z.im:ℂ)*Complex.I

theorem approx_error (m : ℕ) (z : ℂ) : ‖z - approx m z‖ ≤ 2/(2:ℝ)^m := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h := add_le_add (rounded_error m z.re) (rounded_error m z.im)
  rw [← add_div,one_add_one_eq_two] at h
  simpa [approx] using h

theorem approx_clear (m : ℕ) (z : ℂ) (hz : ‖z‖+1 ≤ (2:ℝ)^m) : Clear field (2^m) (m+1) (approx m z) := by
  have hr := rounded_clear m z.re ((add_le_add_left (Complex.abs_re_le_norm z) 1).trans hz)
  have hi := (rounded_clear m z.im ((add_le_add_left (Complex.abs_im_le_norm z) 1).trans hz)).mul clearI
  rw [mul_one,add_zero] at hi
  exact hr.add hi

end
end ZilberPink.Precision.Gaussian
