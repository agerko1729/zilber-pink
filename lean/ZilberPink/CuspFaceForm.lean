import ZilberPink.CuspBalanceTwist

/-!
# Two large terms in a vanishing bivariate polynomial
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

def coeff (P : Bivar) (i : ℕ × ℕ) := (P.coeff i.1).coeff i.2

def terms (P : Bivar) : Finset (ℕ × ℕ) :=
  ((Finset.range (P.natDegree+1)) ×ˢ (Finset.range (CuspBalance.innerDegree P+1))).filter (fun i => coeff P i ≠ 0)

theorem mem_terms {P : Bivar} {i : ℕ × ℕ} : i ∈ terms P ↔ coeff P i ≠ 0 := by
  rw [terms,Finset.mem_filter,Finset.mem_product,Finset.mem_range,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hi := le_natDegree_of_ne_zero (show P.coeff i.1 ≠ 0 by intro he; simp [coeff,he] at h)
  have hj := (le_natDegree_of_ne_zero h).trans (CuspBalance.degree_le_inner P i.1)
  omega

theorem nonempty_terms {P : Bivar} (h : P ≠ 0) : (terms P).Nonempty := by
  exact ⟨(P.natDegree,P.leadingCoeff.natDegree),
    mem_terms.mpr (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h))⟩

def term (P : Bivar) (x y : ℂ) (i : ℕ × ℕ) := coeff P i * (x^i.1*y^i.2)

theorem value_terms (P : Bivar) (x y : ℂ) : value P x y = ∑ i ∈ terms P, term P x y i := by
  rw [terms,Finset.sum_filter]
  have he (i : ℕ × ℕ) : (if coeff P i ≠ 0 then term P x y i else 0) = term P x y i := by
    by_cases h : coeff P i = 0 <;> simp [h,term]
  simp only [he,Finset.sum_product,← Fin.sum_univ_eq_sum_range]
  exact value_eq_sum _ _ P le_rfl (CuspBalance.degree_le_inner P) _ _

def order (u v : ℝ) (i : ℕ × ℕ) := i.1*u+i.2*v

theorem norm_term {u v : ℝ} {x y : ℂ} (hx : ‖x‖ = Real.exp u) (hy : ‖y‖ = Real.exp v)
    (P : Bivar) (i : ℕ × ℕ) : ‖term P x y i‖ = ‖coeff P i‖ * Real.exp (order u v i) := by
  rw [term,norm_mul,norm_mul,norm_pow,norm_pow,hx,hy,order,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]

theorem exists_close_orders {P : Bivar} (hP : P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℂ) (u v : ℝ), ‖x‖ = Real.exp u → ‖y‖ = Real.exp v → value P x y = 0 →
      ∃ i ∈ terms P, ∃ j ∈ terms P, i ≠ j ∧ |order u v i - order u v j| ≤ C := by
  let A := ∑ i ∈ terms P, ‖coeff P i‖
  obtain ⟨B,hB⟩ := ((terms P).finite_toSet.image (fun i => A/‖coeff P i‖)).bddAbove
  let C := max 1 B
  have hc (i : ℕ × ℕ) (hi : i ∈ terms P) : A ≤ ‖coeff P i‖ * Real.exp C := by
    rw [mul_comm,← div_le_iff₀ (norm_pos_iff.mpr (mem_terms.mp hi))]
    exact ((hB ⟨i,hi,rfl⟩).trans (le_max_right 1 B)).trans (by linarith [Real.add_one_le_exp C])
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),fun x y u v hx hy h => ?_⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (terms P) (order u v) (nonempty_terms hP)
  let s := (terms P).erase i
  let t := term P x y
  have hh : t i = -(∑ k ∈ s, t k) := by
    rw [value_terms,← Finset.add_sum_erase _ _ hi] at h
    exact eq_neg_of_add_eq_zero_left h
  have hp : 0 < ‖coeff P i‖ := norm_pos_iff.mpr (mem_terms.mp hi)
  have hs : s.Nonempty := by
    by_contra! hn
    rw [hn,Finset.sum_empty,neg_zero] at hh
    have hn := norm_term hx hy P i
    rw [show term P x y i = 0 from hh,norm_zero] at hn
    exact (mul_pos hp (Real.exp_pos _)).ne hn
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image s (order u v) hs
  have hji := Finset.mem_erase.mp hj
  refine ⟨i,hi,j,hji.2,hji.1.symm,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (hmax j hji.2)),sub_le_iff_le_add,← Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖t i‖ := (norm_term hx hy P i).symm
    _ ≤ ∑ k ∈ s, ‖t k‖ := by rw [hh,norm_neg]; exact norm_sum_le ..
    _ ≤ (∑ k ∈ s, ‖coeff P k‖) * Real.exp (order u v j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [show ‖t k‖ = _ from norm_term hx hy P k]
      gcongr
      exact hj' k hk
    _ ≤ A * Real.exp (order u v j) := mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun _ _ _ => norm_nonneg _)) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Real.exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc i hi) (Real.exp_pos _).le

end
end ZilberPink.Legendre.CuspFace
