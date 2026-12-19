import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Ordering the exponential decay rates of a finite list of monomials
-/

namespace ZilberPink.Separation.Curve

open Filter Polynomial

variable {d : ℕ}

noncomputable def rate (e : Fin d →₀ ℕ) : Polynomial ℝ :=
  ∑ i : Fin d, C (e i : ℝ) * X^(i.val+1)

theorem eval_rate (e : Fin d →₀ ℕ) (t : ℝ) :
    (rate e).eval t = ∑ i, (e i : ℝ) * t^(i.val+1) := by
  simp [rate,eval_finsetSum]

private theorem coeff_rate (e : Fin d →₀ ℕ) (i : Fin d) : (rate e).coeff (i.val+1) = e i := by
  rw [rate,finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow,if_neg (by exact fun h => hji (Fin.ext (by omega)))]
  · simp

private theorem rate_injective : Function.Injective (rate (d := d)) := by
  intro e f h
  ext i
  have he := congrArg (fun p : Polynomial ℝ => p.coeff (i.val+1)) h
  simp only [coeff_rate] at he
  exact_mod_cast he

theorem gap_tendsto (e : Fin d →₀ ℕ) :
    Tendsto (fun t : ℝ => t^(d+1) - (rate e).eval t) atTop atTop := by
  let p : Polynomial ℝ := X^(d+1)
  have hd : (rate e).degree < p.degree := by
    rw [show p = X^(d+1) from rfl,degree_X_pow,degree_lt_iff_coeff_zero]
    intro k hk
    rw [rate,finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul_X_pow,if_neg (by omega)]
  have hp := (p - rate e).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [degree_sub_eq_left_of_degree_lt hd,show p = X^(d+1) from rfl,degree_X_pow]; exact_mod_cast Nat.succ_pos d)
    (by rw [leadingCoeff_sub_of_degree_lt hd]; simp [p])
  simpa only [p,eval_sub,eval_pow,eval_X] using hp

theorem exists_least_rate (s : Finset (Fin d →₀ ℕ)) (hs : s.Nonempty) :
    ∃ e ∈ s, ∀ j ∈ s, j ≠ e → Tendsto (fun t : ℝ => (rate j).eval t - (rate e).eval t) atTop atTop := by
  have h (j e : Fin d →₀ ℕ) : ∀ᶠ t : ℝ in atTop, j ≠ e → (rate e).eval t ≤ (rate j).eval t →
      Tendsto (fun x : ℝ => (rate j).eval x - (rate e).eval x) atTop atTop := by
    by_cases he : j = e
    · exact .of_forall fun _ hn => (hn he).elim
    let p := rate j - rate e
    have hp : p ≠ 0 := sub_ne_zero.mpr (rate_injective.ne he)
    have hd : 0 < p.degree := degree_pos_of_root hp (a := 0) (by simp [p,IsRoot,eval_rate])
    rcases le_total 0 p.leadingCoeff with hpos | hneg
    · have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hd hpos
      simp only [p,eval_sub] at ht
      exact .of_forall fun _ _ _ => ht
    have ht := (p.tendsto_atBot_of_leadingCoeff_nonpos hd hneg).eventually_lt_atBot 0
    filter_upwards [ht] with t hlt _ hle
    simp only [p,eval_sub,sub_neg] at hlt
    exact (hlt.not_ge hle).elim
  have hall : ∀ᶠ t : ℝ in atTop, ∀ j ∈ s, ∀ e ∈ s, j ≠ e → (rate e).eval t ≤ (rate j).eval t →
      Tendsto (fun x : ℝ => (rate j).eval x - (rate e).eval x) atTop atTop :=
    (Finset.eventually_all _).mpr fun j _ => (Finset.eventually_all _).mpr fun e _ => h j e
  obtain ⟨t,ht⟩ := hall.exists
  obtain ⟨e,he,hm⟩ := Finset.exists_min_image s (fun j => (rate j).eval t) hs
  exact ⟨e,he,fun j hj hn => ht j hj e he hn (hm j hj)⟩

end ZilberPink.Separation.Curve
