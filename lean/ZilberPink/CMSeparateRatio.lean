import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounds for rational functions from separation of their poles

The degree condition rules out a pole at infinity. Multiplying
each simple reciprocal by $1 + |t|$ absorbs the growth of the
numerator and costs only a constant depending on the pole.
-/

namespace ZilberPink.Legendre.CM

open Polynomial
noncomputable section

private theorem scaled_inv_sub (z v : ℂ) :
    (1+‖z‖)*‖(z-v)⁻¹‖ ≤ 1 + (1+‖v‖)*‖(z-v)⁻¹‖ := by
  by_cases h : z = v
  · simp [h]
  have hn : ‖z‖ ≤ ‖z-v‖ + ‖v‖ := by simpa using norm_add_le (z-v) v
  have he : ‖z-v‖*‖(z-v)⁻¹‖ = 1 := by
    rw [← norm_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h),norm_one]
  calc
    _ ≤ (1+(‖z-v‖+‖v‖))*‖(z-v)⁻¹‖ := by gcongr
    _ = _ := by linear_combination he

variable {α : Type*} {S : ℕ → Set α} {t : α → ℂ} {k : ℕ}

private theorem inv_roots_bound (hs : ∀ {m x}, x ∈ S m → 0 < m)
    (r : Multiset ℂ)
    (h : ∀ v ∈ r, ∃ C : ℝ, 0 < C ∧ ∀ {m x}, x ∈ S m → ‖(t x-v)⁻¹‖ ≤ C * (m:ℝ)^k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m x}, x ∈ S m →
      (1+‖t x‖)^r.card * ‖(r.map (t x-·)).prod⁻¹‖ ≤ A * (m:ℝ)^(k*r.card) := by
  induction r using Multiset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @cons v r ih =>
    obtain ⟨C,hC,hb⟩ := h v (by simp)
    obtain ⟨B,hB,hr⟩ := ih fun u hu => h u (by simp [hu])
    let L := 1 + (1+‖v‖)*C
    have hl : 0 < L := by unfold L; positivity
    refine ⟨L*B,mul_pos hl hB,fun {m x} hx => ?_⟩
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hs hx)
    have hf : (1+‖t x‖)*‖(t x-v)⁻¹‖ ≤ L * (m:ℝ)^k := by
      calc
        _ ≤ 1 + (1+‖v‖)*‖(t x-v)⁻¹‖ := scaled_inv_sub _ _
        _ ≤ (m:ℝ)^k + (1+‖v‖)*(C*(m:ℝ)^k) :=
          add_le_add (one_le_pow₀ hm) (mul_le_mul_of_nonneg_left (hb hx) (by positivity))
        _ = _ := by unfold L; ring
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,mul_inv_rev,norm_mul,
      pow_succ,Nat.mul_succ,pow_add]
    calc
      _ = ((1+‖t x‖)*‖(t x-v)⁻¹‖) * ((1+‖t x‖)^r.card * ‖(r.map (t x-·)).prod⁻¹‖) := by ring
      _ ≤ (L*(m:ℝ)^k) * (B*(m:ℝ)^(k*r.card)) := mul_le_mul hf (hr hx) (by positivity) (by positivity)
      _ = _ := by ring

private theorem eval_bound (p : Polynomial ℂ) (d : ℕ) (hp : p.natDegree ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1+‖z‖)^d := by
  let s := Finset.range (d+1)
  refine ⟨(∑ i ∈ s, ‖p.coeff i‖) + 1,by positivity,fun z => ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  calc
    _ ≤ ∑ i ∈ s, ‖p.coeff i‖ * (1+‖z‖)^d := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul,norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact le_add_of_nonneg_right zero_le_one

theorem ratio_bound (p q : Polynomial ℂ) (hd : p.natDegree ≤ q.natDegree)
    (hs : ∀ {m x}, x ∈ S m → 0 < m)
    (h : ∀ v ∈ q.roots, ∃ C : ℝ, 0 < C ∧ ∀ {m x}, x ∈ S m → ‖(t x-v)⁻¹‖ ≤ C * (m:ℝ)^k) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m x}, x ∈ S m → ‖p.eval (t x) / q.eval (t x)‖ ≤ A * (m:ℝ)^(k*q.natDegree) := by
  obtain ⟨B,hB,hr⟩ := inv_roots_bound hs q.roots h
  obtain ⟨C,hC,hp⟩ := eval_bound p _ hd
  let L := 1 + ‖q.leadingCoeff⁻¹‖
  have hl : 0 < L := by unfold L; positivity
  have he : ‖q.leadingCoeff⁻¹‖ ≤ L := le_add_of_nonneg_left zero_le_one
  let hq := IsAlgClosed.splits q
  rw [← hq.natDegree_eq_card_roots] at hr
  refine ⟨C*L*B,by positivity,fun {m x} hx => ?_⟩
  rw [hq.eval_eq_prod_roots,div_eq_mul_inv,mul_inv_rev,norm_mul,norm_mul]
  calc
    _ ≤ (C * (1+‖t x‖)^q.natDegree) * (‖(q.roots.map (t x-·)).prod⁻¹‖ * L) :=
      mul_le_mul (hp _) (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity) (by positivity)
    _ = C*L*((1+‖t x‖)^q.natDegree * ‖(q.roots.map (t x-·)).prod⁻¹‖) := by ring
    _ ≤ C*L*(B*(m:ℝ)^(k*q.natDegree)) := mul_le_mul_of_nonneg_left (hr hx) (by positivity)
    _ = _ := by ring

end
end ZilberPink.Legendre.CM
