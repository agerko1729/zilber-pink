import Mathlib.NumberTheory.NumberField.House
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import ZilberPink.Spectrum.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conjugate norm bounds at a dyadic congruence

A nonzero algebraic integer has a conjugate of norm at least one.
In particular, two does not divide one in the ring of integers.
Reducing a matrix congruent to the identity modulo two therefore
shows that its determinant is nonzero.
-/

namespace ZilberPink.Spectrum
open NumberField
open scoped NumberField
variable {K β : Type*} [Field K] [NumberField K] [Fintype β] [DecidableEq β]

private theorem indivisible {y : K} (hy : y ≠ 0) {w : ℕ} (hw : house y < (2 : ℝ) ^ w)
    {n : ℕ} (hn : 0 < n) : ¬ ∃ a : 𝓞 K, y ^ n = 2 ^ (w * n) * (a : K) := by
  rintro ⟨a, he⟩
  have ha : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hy (by simpa using he)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm ha
  have hh := pow_lt_pow_left₀ ((norm_embedding_le_house y σ).trans_lt hw) (norm_nonneg _) hn.ne'
  rw [← norm_pow, ← map_pow, he, map_mul, map_pow, map_ofNat, norm_mul, norm_pow,
    show ‖(2 : ℂ)‖ = 2 by norm_num, ← pow_mul] at hh
  exact hh.not_ge (le_mul_of_one_le_right (by positivity) hσ)

theorem odd_det_large (A : Matrix β β (𝓞 K)) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ (((1 - (2 : ℕ) • A).det : 𝓞 K) : K)‖ := by
  apply exists_conjugate_one_le_norm
  intro he
  let I := Ideal.span {(2 : 𝓞 K)}
  let f := Ideal.Quotient.mk I
  have ht : f 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hA : f.mapMatrix ((2 : ℕ) • A) = 0 := by
    ext i j
    change f ((2 : ℕ) • A i j) = 0
    rw [nsmul_eq_mul, Nat.cast_ofNat, map_mul, ht, zero_mul]
  have hh := f.map_det (1 - (2 : ℕ) • A)
  rw [he, map_zero, map_sub, map_one, hA, sub_zero, Matrix.det_one] at hh
  have hv : f 1 = 0 := (map_one f).trans hh.symm
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv)
  have hb : house (1 : K) < (2 : ℝ) ^ 1 := by
    rw [show (1 : K) = (↑(1 : ℤ) : K) by simp, house_intCast]
    norm_num
  refine indivisible one_ne_zero hb Nat.zero_lt_one ⟨a, ?_⟩
  simpa using congrArg (algebraMap (𝓞 K) K) ha

/-- The congruence is imposed entry by entry in the number field. -/
theorem det_large_of_even_difference (M : Matrix β β K)
    (h : ∀ i j, ∃ a : 𝓞 K, (1 - M) i j = 2 * (a : K)) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ M.det‖ := by
  choose a ha using h
  let A : Matrix β β (𝓞 K) := a
  let f := algebraMap (𝓞 K) K
  have hh : f.mapMatrix ((2 : ℕ) • A) = 1 - M := by
    ext i j
    change f ((2 : ℕ) • a i j) = (1 - M) i j
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, ha]
  obtain ⟨σ, hσ⟩ := odd_det_large A
  change 1 ≤ ‖σ (f (1 - (2 : ℕ) • A).det)‖ at hσ
  rw [f.map_det, map_sub, map_one, hh, sub_sub_cancel] at hσ
  exact ⟨σ, hσ⟩

end ZilberPink.Spectrum

/-!
## Small determinants from a low-rank approximation

In the multilinear expansion a nonzero term keeps at most as
many original rows as the rank. All other rows supply small factors.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {β K : Type*} [Fintype β] [DecidableEq β] [Field K]
local notation "d" => Fintype.card β

private theorem row_estimate (M : Matrix β β ℂ) (b : β → ℝ) (hb : ∀ i j, ‖M i j‖ ≤ b i) :
    ‖M.det‖ ≤ (d : ℝ)^d * ∏ i, b i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm β, ∏ i, b i := by
      refine Finset.sum_le_sum fun π _ => ?_
      have hh : ‖∏ i, M i (π i)‖ ≤ ∏ i, b i := by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i (π i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he <;> simpa [he] using hh
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow d)
        (Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hb i i))

private theorem kept_rows (A M : Matrix β β K) (s : Finset β)
    (hs : ∀ i ∈ s, M i = A i) (hn : M.det ≠ 0) : s.card ≤ A.rank := by
  let U := fun i : s => M i.val
  have hi : LinearIndependent K U :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hn).comp (fun i : s => i.val) Subtype.val_injective
  have ht : Set.range U ⊆ Set.range A.row := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, (hs i i.property).symm⟩
  rw [A.rank_eq_finrank_span_row]
  simpa only [finrank_span_eq_card hi, Fintype.card_coe] using
    Submodule.finrank_mono (Submodule.span_mono (R := K) ht)

theorem det_perturb (A E : Matrix β β K) (σ : K →+* ℂ) {r : ℕ} {a e : ℝ}
    (hr : A.rank ≤ r) (ha : 1 ≤ a) (he : 0 ≤ e) (he' : e ≤ 1)
    (hA : ∀ i j, ‖σ (A i j)‖ ≤ a) (hE : ∀ i j, ‖σ (E i j)‖ ≤ e) :
    ‖σ (A + E).det‖ ≤ (2 * (d : ℝ))^d * a^r * e^(d - r) := by
  let M (s : Finset β) : Matrix β β K := s.piecewise A E
  have h : (A + E).det = ∑ s, (M s).det := Matrix.detRowAlternating.map_add_univ A E
  have hb (s : Finset β) : ‖σ (M s).det‖ ≤ (d : ℝ)^d * a^r * e^(d - r) := by
    by_cases hz : (M s).det = 0
    · rw [hz, map_zero, norm_zero]; positivity
    have hs := (kept_rows A (M s) s (fun i hi => by simp [M, hi]) hz).trans hr
    let b := fun i => (if i ∈ s then a else 1) * (if i ∈ sᶜ then e else 1)
    have hg (i j) : ‖(σ.mapMatrix (M s)) i j‖ ≤ b i := by
      change ‖σ (M s i j)‖ ≤ _
      by_cases hi : i ∈ s
      · simpa [M, hi, b] using hA i j
      simpa [M, hi, b] using hE i j
    rw [σ.map_det]
    refine (row_estimate _ b hg).trans ?_
    unfold b
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Fintype.prod_ite_mem, Finset.prod_const,
      Finset.prod_const, Finset.card_compl, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ ha hs)
      (pow_le_pow_of_le_one he he' (Nat.sub_le_sub_left hs d)) (by positivity) (by positivity)) (by positivity)
  rw [h, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hb s).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_pow, mul_assoc]

end
end ZilberPink.Spectrum

/-!
## An exponential rank gap forces a small determinant

The accuracy is fixed before the entry bound. Only the threshold
on the length depends on the latter.
-/

namespace ZilberPink.Spectrum

private theorem det_lt_one (n b L d r : ℕ) (hn : 1 ≤ n)
    (hd : d ≤ 2 ^ (b*n)) (hr : (b+2+L)*r < d) :
    (2*(d:ℝ))^d * ((2:ℝ)^(L*n))^r * (((2:ℝ)^((b+2)*n))⁻¹)^(d-r) < 1 := by
  have hh : 2*(d:ℝ) ≤ (2:ℝ)^((b+1)*n) := by
    have hd' : (d:ℝ) ≤ 2^(b*n) := by exact_mod_cast hd
    rw [add_mul, one_mul, pow_add, mul_comm 2]
    apply mul_le_mul hd' _ (by positivity) (by positivity)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have ht : r ≤ d := (Nat.le_mul_of_pos_left r (by omega : 0 < b+2+L)).trans hr.le
  have he : (b+1)*d + L*r < (b+2)*(d-r) := by
    have := Nat.sub_add_cancel ht
    nlinarith
  have he' : (b+1)*n*d + L*n*r < (b+2)*n*(d-r) := by
    convert Nat.mul_lt_mul_of_pos_right he hn using 1 <;> ring
  rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh d) (by positivity)).trans_lt ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) he'

/-- A test with sufficiently accurate low error defeats every admissible
growth constant if the number of common labels goes down. -/
theorem rank_gap {m h : ℕ} (hh : h < m) :
    ∃ (u : ℝ) (w : ℕ), 1 < u ∧ 0 < w ∧ ∀ (L N : ℕ), ∃ n ≥ N, 0 < n ∧
      ∀ r : ℕ, (r:ℝ) ≤ u^n →
      (2*(m^n:ℕ))^(m^n) * ((2:ℝ)^(L*n))^(r*h^n) *
        (((2:ℝ)^(w*n))⁻¹)^(m^n-r*h^n) < 1 := by
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (m:ℝ) (by norm_num : 1 < (2:ℝ))
  have hb' : m ≤ 2^b := by exact_mod_cast hb.le
  by_cases hz : h = 0
  · subst h
    refine ⟨2, b+2, by norm_num, by omega, fun L N => ⟨N+1, by omega, by omega, fun r _ => ?_⟩⟩
    apply det_lt_one _ b _ _ _ (by omega)
    · rw [pow_mul]; exact Nat.pow_le_pow_left hb' _
    · simpa using (pow_pos hh (N+1))
  have hp : (0:ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hl : (h:ℝ) < m := by exact_mod_cast hh
  obtain ⟨u, hu, hu'⟩ := exists_between ((one_lt_div hp).mpr hl)
  have hh' : 1 < (m:ℝ)/(u*h) := (one_lt_div (by positivity)).mpr ((lt_div_iff₀ hp).mp hu')
  refine ⟨u, b+2, hu, by omega, fun L N => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (↑(b+2+L):ℝ) hh'
  let n := k+N+1
  refine ⟨n, by unfold n; omega, by unfold n; omega, fun r hr => ?_⟩
  apply det_lt_one _ b _ _ _ (by unfold n; omega)
  · rw [pow_mul]; exact Nat.pow_le_pow_left hb' _
  have ha := hk.trans_le (pow_le_pow_right₀ hh'.le (show k ≤ n by unfold n; omega))
  rw [div_pow, lt_div_iff₀ (by positivity), mul_pow] at ha
  have ht := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (pow_nonneg hp.le n))
    (Nat.cast_nonneg (b+2+L))).trans_lt ha
  exact_mod_cast ht

end ZilberPink.Spectrum
