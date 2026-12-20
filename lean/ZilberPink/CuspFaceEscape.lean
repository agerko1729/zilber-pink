import ZilberPink.CuspFaceLower
import ZilberPink.CuspBranchesEquation

/-!
# Escaping conjugates in any nonzero polynomial relation
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CM CuspBalance CuspBranches

/-- If the first conjugate is principal and neither coordinate remains
bounded, a match of bounded determinant is unavoidable. -/
theorem escape {P : Bivar} (hP : P ≠ 0) :
    ∃ (R : ℝ) (B : ℕ), ∀ᶠ n : ℕ in atTop, ∀ x y, Dominant n x y → jInvariant x = modulus n →
      value P (jInvariant x) (jInvariant y) = 0 → ‖jInvariant y‖ ≤ R ∨ Matched B (jInvariant x) (jInvariant y) := by
  obtain ⟨Q,hq,ha,hs⟩ := exists_algebraic hP
  obtain ⟨R,hR,h⟩ := exists_annulus hq
  let f := fun a : ℕ × ℕ => limitDet a.1 a.2
  let B := (slopes Q).sup f
  have he := eventually_all.mpr (fun a : slopes Q => excludes R hq ha a.property)
  refine ⟨Real.exp R,B,?_⟩
  filter_upwards [he,CuspGeneral.principal_gain (Real.exp R) 0] with n he hn x y hxy hx hh
  rw [pow_zero,mul_one,← hx] at hn
  by_cases hy : ‖jInvariant y‖ ≤ Real.exp R
  · exact .inl hy
  refine .inr ?_
  by_contra hm
  have hQ := hs _ _ (exceptional_j_algebraic hxy.1) (exceptional_j_algebraic hxy.2.1) hh
  obtain ⟨a,ha',t,v,ht,hv,hl⟩ := h _ _ hn (lt_of_not_ge hy) hQ
  have hr : Balanced R a n v :=
    ⟨x,y,t,hxy,fun hk => hm (hk.mono (Finset.le_sup (f:=f) ha')),ht,hv,hl⟩
  exact he ⟨a,ha'⟩ t v hl hr (ht.symm.trans hx) (by rwa [ht,hv] at hQ)

theorem lead_bound (P : Bivar) (R : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y, 1 ≤ ‖x‖ → ‖y‖ ≤ R → value P x y = 0 → ‖x‖*‖P.leadingCoeff.eval y‖ ≤ A := by
  choose B hB hb using fun i => eval_bound R (P.coeff i)
  let S := Finset.range P.natDegree
  let A := ∑ i ∈ S, B i
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left ..),fun x y hx hy hz => le_trans ?_ (le_max_right ..)⟩
  let f := fun i => (P.coeff i).eval y*x^i
  have he : P.leadingCoeff.eval y * x^P.natDegree = -(∑ i ∈ S, f i) := by
    rw [value,eval₂_eq_sum_range,Finset.sum_range_succ] at hz
    exact eq_neg_of_add_eq_zero_right hz
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hx) P.natDegree)
  calc
    _ = ‖x‖*‖P.leadingCoeff.eval y * x^P.natDegree‖ := by rw [norm_mul,norm_pow,mul_assoc]
    _ = ‖x‖*‖∑ i ∈ S, f i‖ := by rw [he,norm_neg]
    _ ≤ ‖x‖*(∑ i ∈ S, ‖f i‖) := mul_le_mul_of_nonneg_left (norm_sum_le ..) (norm_nonneg _)
    _ ≤ _ := by
      unfold A
      rw [Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      unfold f
      rw [norm_mul,norm_pow,mul_left_comm,← pow_succ']
      exact mul_le_mul (hb i y hy) (pow_le_pow_right₀ hx (Finset.mem_range.mp hi)) (by positivity) (hB i).le

theorem alternative {P : Bivar} (hP : P ≠ 0) :
    ∃ (R A : ℝ) (B : ℕ), 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ x y, Dominant n x y → jInvariant x = modulus n →
      value P (jInvariant x) (jInvariant y) = 0 →
        (‖jInvariant y‖ ≤ R ∧ ‖modulus n‖ * ‖P.leadingCoeff.eval (jInvariant y)‖ ≤ A) ∨
          Matched B (jInvariant x) (jInvariant y) := by
  obtain ⟨R,B,h⟩ := escape hP
  obtain ⟨A,hA,hb⟩ := lead_bound P R
  refine ⟨R,A,B,hA,?_⟩
  filter_upwards [h,CuspGeneral.principal_gain 1 0] with n h hn x y hxy hx hh
  rcases h x y hxy hx hh with hh' | hh'
  · rw [pow_zero,mul_one,← hx] at hn
    exact .inl ⟨hh',hx ▸ hb _ _ hn.le hh' hh⟩
  exact .inr hh'

end
end ZilberPink.Legendre.CuspFace
