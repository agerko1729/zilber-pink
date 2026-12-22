import ZilberPink.QuadraticSum.Character
import ZilberPink.QuadraticSum.Summation
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Removing finitely many Euler factors in a real Dirichlet sum

At a positive real exponent each removed factor is positive. For
two quadratic characters agreeing on the complement of finitely
many primes, a zero of either Dirichlet sum is a zero of both.
Only convergence at the given real exponent is used.
-/

namespace ZilberPink.QuadraticSum

open Filter
open scoped Topology
noncomputable section

theorem tendsto_L {c : ℕ → ℝ} {q s : ℝ} (h : Bounded c q) (hs : 0 < s) :
    Tendsto (W c s) atTop (𝓝 (L c s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := (tendsto_rpow_neg_atTop hs).const_mul (2*q)
  rw [mul_zero] at h₁
  filter_upwards [eventually_ge_atTop 1,h₁.eventually (gt_mem_nhds hε)] with x hx ht
  exact (error_L h hs hx).trans_lt ht

private def remove (f : ℕ → ℝ) (a n : ℕ) := if n.Coprime a then f n else 0

private theorem remove_mul {f : ℕ → ℝ} (h : ∀ n k, f (n*k) = f n*f k) (a n k : ℕ) :
    remove f a (n*k) = remove f a n * remove f a k := by
  simp only [remove,Nat.coprime_mul_iff_left,h]
  split_ifs <;> simp_all

private theorem remove_twice (f : ℕ → ℝ) (a b : ℕ) :
    remove f (a*b) = remove (remove f b) a := by
  funext n
  simp only [remove,Nat.coprime_mul_iff_right,ite_and]

private theorem mem_range {x : ℝ} {n : ℕ} :
    n ∈ Finset.Icc 1 ⌊x⌋₊ ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,(Nat.le_floor_iff' (by omega)).mp h⟩
  rintro ⟨hn,h⟩
  exact ⟨hn,Nat.le_floor h⟩

private theorem multiples {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x/(p:ℝ)⌋₊, f (p*n)) =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·), f n := by
  have ht : (0:ℝ) < p := Nat.cast_pos.mpr hp
  have he (n : ℕ) : n ∈ Finset.Icc 1 ⌊x/(p:ℝ)⌋₊ ↔ p*n ∈ Finset.Icc 1 ⌊x⌋₊ := by
    rw [mem_range,mem_range,le_div_iff₀ ht,Nat.cast_mul,mul_comm (n:ℝ)]
    exact and_congr_left fun _ => (mul_pos_iff_of_pos_left hp).symm
  refine Finset.sum_bij (fun n _ => p*n) (fun n hn =>
    Finset.mem_filter.mpr ⟨(he n).mp hn,dvd_mul_right ..⟩) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ hh => mul_left_cancel₀ hp.ne' hh
  intro n hn
  obtain ⟨ht',k,rfl⟩ := Finset.mem_filter.mp hn
  exact ⟨k,(he k).mpr ht',rfl⟩

private theorem W_remove {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (hf : ∀ n k, f (n*k) = f n*f k)
    (s x : ℝ) :
    W (remove f p) s x = W f s x - (f p*(p:ℝ)^(-s))*W f s (x/(p:ℝ)) := by
  have he : (f p*(p:ℝ)^(-s))*W f s (x/(p:ℝ)) =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (p ∣ ·), f n*(n:ℝ)^(-s) := by
    rw [←multiples hp.pos,W,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  rw [he,W,W,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [remove,show i.Coprime p ↔ ¬ p ∣ i from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
  by_cases hd : p ∣ i <;> simp [hd]

private theorem limit_remove {f : ℕ → ℝ} {s T : ℝ}
    (hs : 0 < s) (hf : ∀ n k, f (n*k) = f n*f k) (hb : ∀ n, f n ≤ 1)
    (h : Tendsto (W f s) atTop (𝓝 T)) :
    ∀ a : ℕ, 0 < a → ∃ U : ℝ, 0 < U ∧ Tendsto (W (remove f a) s) atTop (𝓝 (U*T)) := by
  intro a
  induction a using induction_on_primes with
  | zero => simp
  | one =>
    intro _
    refine ⟨1,zero_lt_one,?_⟩
    rw [one_mul,show remove f 1 = f from funext fun n => by simp [remove]]
    exact h
  | prime_mul p a hp ih =>
    intro ha
    obtain ⟨U,hU,hu⟩ := ih (Nat.pos_of_ne_zero (by intro h₀; simp [h₀] at ha))
    let g := remove f a
    let D := g p * (p:ℝ)^(-s)
    have hd : D < 1 := by
      have h₁ : g p ≤ 1 := by unfold g remove; split_ifs; exact hb p; exact zero_le_one
      have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      exact (mul_le_of_le_one_left (by positivity) h₁).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg ht (neg_neg_of_pos hs))
    refine ⟨(1-D)*U,mul_pos (sub_pos.mpr hd) hU,?_⟩
    have ht : Tendsto (fun x : ℝ => x/(p:ℝ)) atTop atTop :=
      Tendsto.atTop_div_const (Nat.cast_pos.mpr hp.pos) tendsto_id
    have hv := hu.sub ((hu.comp ht).const_mul D)
    rw [show U*T-D*(U*T) = (1-D)*U*T by ring] at hv
    rw [remove_twice]
    apply hv.congr'
    exact .of_forall fun x => (W_remove hp (remove_mul hf a) s x).symm

/-- Characters from the same square class have the same real
zeros in the positive half-line wherever their partial sums are bounded. -/
theorem L_zero_iff_of_square {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : IsSquare (m*k))
    {q r s : ℝ} (h₁ : Bounded (chi m) q) (h₂ : Bounded (chi k) r) (hs : 0 < s) :
    L (chi m) s = 0 ↔ L (chi k) s = 0 := by
  have ht (n : ℕ) (q : ℝ) (h : Bounded (chi n) q) := limit_remove hs (chi_mul n)
    (fun t => (le_abs_self _).trans (chi_abs_le n t)) (tendsto_L h hs) (2*m*k) (by positivity)
  obtain ⟨u,hu,ht₁⟩ := ht m q h₁
  obtain ⟨v,hv,ht₂⟩ := ht k r h₂
  have hh : remove (chi m) (2*m*k) = remove (chi k) (2*m*k) := by
    funext n
    unfold remove
    split_ifs with hn
    · exact chi_eq_of_square he hn
    rfl
  rw [hh] at ht₁
  have hv' := tendsto_nhds_unique ht₁ ht₂
  rw [← mul_eq_zero_iff_left hu.ne',hv',mul_eq_zero_iff_left hv.ne']

end
end ZilberPink.QuadraticSum
