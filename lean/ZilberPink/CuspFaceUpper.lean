import ZilberPink.CuspFaceSlope

/-!
# The leading polynomial along a given cusp order
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

def weight (a i : ℕ × ℕ) := a.2*i.1+a.1*i.2

def level (P : Bivar) (a : ℕ × ℕ) := (terms P).sup (weight a)

def highest (P : Bivar) (a : ℕ × ℕ) := (terms P).filter (fun i => weight a i = level P a)

def face (P : Bivar) (a : ℕ × ℕ) := ∑ i ∈ highest P a, monomial i.2 (coeff P i)

variable {P : Bivar} {a : ℕ × ℕ}

theorem face_ne (hP : P ≠ 0) (ha : 0 < a.2) : face P a ≠ 0 := by
  obtain ⟨i,hi,hw⟩ := Finset.exists_mem_eq_sup (terms P) (nonempty_terms hP) (weight a)
  have hm : i ∈ highest P a := Finset.mem_filter.mpr ⟨hi,hw.symm⟩
  have he : (face P a).coeff i.2 = coeff P i := by
    rw [face,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial_same]
    · intro j hj hn
      apply coeff_monomial_of_ne
      intro he
      exact hn (Prod.ext (by
        have hu : weight a j = weight a i := (Finset.mem_filter.mp hj).2.trans hw
        unfold weight at hu
        rw [he,add_left_inj] at hu
        exact Nat.eq_of_mul_eq_mul_left ha hu) he.symm)
    exact fun ht => (ht hm).elim
  intro hh
  rw [hh,coeff_zero] at he
  exact mem_terms.mp hi he.symm

theorem specialize_term (P : Bivar) (a : ℕ × ℕ) (t v : ℂ) (i : ℕ × ℕ) :
    term P (t^a.2) (v*t^a.1) i = t^(weight a i) * (coeff P i * v^i.2) := by
  rw [term,weight,pow_add,pow_mul,pow_mul,mul_pow]
  ring

theorem highest_sum (P : Bivar) (a : ℕ × ℕ) (t v : ℂ) :
    ∑ i ∈ highest P a, term P (t^a.2) (v*t^a.1) i = t^(level P a) * (face P a).eval v := by
  rw [face,eval_finsetSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [specialize_term,(Finset.mem_filter.mp hi).2,eval_monomial]

theorem upper (P : Bivar) (a : ℕ × ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t v, Annulus C t v → value P (t^a.2) (v*t^a.1) = 0 →
      ‖t‖*‖(face P a).eval v‖ ≤ K := by
  let s := terms P \ highest P a
  let k := fun i : ℕ × ℕ => ‖coeff P i‖*(Real.exp C)^i.2
  let K := ∑ i ∈ s, k i
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),fun t v h hh => le_trans ?_ (le_max_right ..)⟩
  let f := term P (t^a.2) (v*t^a.1)
  have he : t^(level P a) * (face P a).eval v = -(∑ i ∈ s, f i) := by
    rw [← highest_sum]
    rw [value_terms,← Finset.sum_sdiff (show highest P a ⊆ terms P from Finset.filter_subset ..)] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hr (i : ℕ × ℕ) (hi : i ∈ s) : ‖t‖ * ‖f i‖ ≤ ‖t‖^(level P a) * k i := by
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
    have hg : weight a i < level P a :=
      lt_of_le_of_ne (Finset.le_sup (f:=weight a) hi) (fun hn => hj (Finset.mem_filter.mpr ⟨hi,hn⟩))
    unfold f k
    rw [specialize_term,norm_mul,norm_mul,norm_pow,norm_pow,← mul_assoc,← pow_succ']
    exact mul_le_mul (pow_le_pow_right₀ h.large hg)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.upper _) (norm_nonneg _))
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le h.large) (level P a))
  calc
    _ = ‖t‖*‖t^(level P a) * (face P a).eval v‖ := by rw [norm_mul,norm_pow]; ring
    _ = ‖t‖*‖∑ i ∈ s, f i‖ := by rw [he,norm_neg]
    _ ≤ ‖t‖*(∑ i ∈ s, ‖f i‖) := mul_le_mul_of_nonneg_left (norm_sum_le ..) (norm_nonneg _)
    _ ≤ _ := by unfold K; rw [Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_le_sum hr

end
end ZilberPink.Legendre.CuspFace
