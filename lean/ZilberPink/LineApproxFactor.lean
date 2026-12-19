import ZilberPink.LineApproxSeparation

/-!
# A root near the center from a small integral linear form

A small irreducible factor obeys the arithmetic test.
A larger one absorbs the one-time depth loss in
the discriminant bound. Additivity of size treats
multiple factors without dropping multiplicities.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {f : Polynomial ℤ} {B : ℝ} {t : ℂ}

def Lower (B : ℝ) (t : ℂ) (f : Polynomial ℤ) : Prop :=
  Real.exp (-B*size f) ≤ ‖(poly f).eval t‖

private theorem Lower.constant (hB : 0 ≤ B) (hf : f ≠ 0) (hd : f.natDegree = 0) : Lower B t f := by
  have hh : (poly f).eval t = (poly f).leadingCoeff := by
    unfold leadingCoeff
    rw [degree_poly,hd]
    conv_lhs => rw [eq_C_of_natDegree_eq_zero ((degree_poly f).trans hd),eval_C]
  unfold Lower
  rw [hh]
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB)
    (size_nonneg hf))).trans (one_le_lc hf)

private theorem Lower.mul {q : Polynomial ℤ} (hf : f ≠ 0) (hq : q ≠ 0) (h : Lower B t f)
    (h' : Lower B t q) : Lower B t (f*q) := by
  unfold Lower
  rw [size_mul hf hq,mul_add,Real.exp_add,poly,Polynomial.map_mul,eval_mul,norm_mul]
  exact mul_le_mul h h' (Real.exp_pos _).le (norm_nonneg _)

theorem lower_of_irreducible (hB : 0 ≤ B) (hf : f ≠ 0)
    (h : ∀ q : Polynomial ℤ, Irreducible q → q.natDegree ≠ 0 → q ∣ f → Lower B t q) : Lower B t f := by
  revert hf h
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit f hf => exact fun _ _ => Lower.constant hB hf.ne_zero (natDegree_eq_zero_of_isUnit hf)
  | mul f i hf hi ih =>
    intro _ h
    have hp := ih hf (fun q hq hd hqf => h q hq hd (hqf.trans (dvd_mul_left _ _)))
    refine Lower.mul hi.ne_zero hf ?_ hp
    rcases eq_or_ne i.natDegree 0 with he|he
    · exact Lower.constant hB hi.ne_zero he
    exact h i hi he (dvd_mul_right _ _)

theorem exists_near_factor {L H : ℝ} (hL : 0 ≤ L) (hB : Real.sqrt L ≤ B) (hb : L ≤ (B-Real.sqrt L)*H)
    (hh : ∀ q : Polynomial ℤ, Irreducible q → q.natDegree ≠ 0 → size q ≤ H → Lower B t q)
    (hf : f ≠ 0) (he : ‖(poly f).eval t‖ < Real.exp (-B*size f)) :
    ∃ (q : Polynomial ℤ) (z : ℂ), Irreducible q ∧ q.natDegree ≠ 0 ∧ size q ≤ size f ∧
      (poly q).eval z = 0 ∧ ‖t-z‖ < Real.exp (-L) := by
  by_contra! hn
  apply he.not_ge
  refine lower_of_irreducible ((Real.sqrt_nonneg _).trans hB) hf ?_
  intro q hq hd hv
  rcases le_total (size q) H with ht|ht
  · exact hh q hq hd ht
  obtain ⟨v,rfl⟩ := hv
  have hv : v ≠ 0 := right_ne_zero_of_mul hf
  have hs : size q ≤ size (q*v) := by rw [size_mul hq.ne_zero hv]; exact le_add_of_nonneg_right (size_nonneg hv)
  have hr := fun z => hn q z hq hd hs
  have hz : (poly q).eval t ≠ 0 := by
    intro he
    have ht := hr t he
    rw [sub_self,norm_zero] at ht
    exact (Real.exp_pos _).not_ge ht
  have hl := log_eval_lower hL hq.ne_zero (poly_separable hq hd) hr
  have h := hb.trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hB))
  exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr hz)).mp (by linarith only [h,hl])

end
end ZilberPink.Precision.LineApprox
