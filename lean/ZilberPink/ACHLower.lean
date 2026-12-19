import ZilberPink.ACHPower
import Mathlib.Analysis.Matrix.Normed

/-!
# Tensor action on a pure level and its first derivative
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Matrix Plucker
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k : ℕ} {a : Fin r → ℤ} {R : Mat r} {x : ℂ} {L : ℤ} {v : Rows r k → ℂ}

private theorem power_lower (hR : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    {s t : Rows r k} (h : level a t ≤ level a s) : power k R s t = (1 : Matrix _ _ ℂ) s t := by
  by_cases he : s = t
  · subst t
    have hd (i) : R i i = 1 := by simp [hR i i le_rfl]
    simp [power,hd]
  rw [one_apply,if_neg he]
  by_contra hn
  have hh (i) (hi : s i ≠ t i) : a (s i) < a (t i) := by
    by_contra! ht
    exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hR _ _ ht,one_apply,if_neg hi]))
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! hz
    exact he (funext hz)
  apply h.not_gt
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ i,hh i hi⟩
  by_cases he' : s j = t j
  · rw [he']
  exact (hh j he').le

theorem act_lower (hR : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (hv : OnLevel a L v) (s : Rows r k) (hs : L ≤ level a s) :
    (power k R).mulVec v s = v s := by
  conv_rhs => rw [← one_mulVec v]
  refine Finset.sum_congr rfl fun t _ => ?_
  change power k R s t * v t = (1 : Matrix _ _ ℂ) s t * v t
  by_cases ht : level a t = L
  · rw [power_lower hR (ht.le.trans hs)]
  rw [hv t ht,mul_zero,mul_zero]

private structure Jet (f : ℂ → ℂ) (x : ℂ) (d : ℤ) : Prop where
  analytic : AnalyticAt ℂ f x
  zero : 0 < d → f x = 0
  first : 1 < d → deriv f x = 0

private theorem Jet.mul {f g : ℂ → ℂ} {d e : ℤ} (hf : Jet f x d) (hg : Jet g x e) :
    Jet (fun t => f t * g t) x (d + e) := by
  refine ⟨hf.analytic.fun_mul hg.analytic,fun h => ?_,fun h => ?_⟩
  · by_cases hl : 0 < d
    · simp [hf.zero hl]
    simp [hg.zero (by omega)]
  rw [deriv_fun_mul hf.analytic.differentiableAt hg.analytic.differentiableAt]
  have h₁ : deriv f x * g x = 0 := by
    by_cases hl : 0 < e
    · rw [hg.zero hl,mul_zero]
    rw [hf.first (by omega),zero_mul]
  have h₂ : f x * deriv g x = 0 := by
    by_cases hl : 0 < d
    · rw [hf.zero hl,zero_mul]
    rw [hg.first (by omega),mul_zero]
  rw [h₁,h₂,add_zero]

private theorem Jet.prod {d : Fin k → ℤ} {F : Fin k → ℂ → ℂ} (h : ∀ j, Jet (F j) x (d j))
    (S : Finset (Fin k)) : Jet (fun t => ∏ j ∈ S, F j t) x (∑ j ∈ S, d j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨analyticAt_const,by simp,by simp⟩
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i).mul ih

variable {A : ℂ → Mat r}

theorem analytic_power (hA : AnalyticAt ℂ A x) (k : ℕ) : AnalyticAt ℂ (fun t => power k (A t)) x := by
  refine analyticAt_pi_iff.mpr fun s => analyticAt_pi_iff.mpr fun t => Finset.analyticAt_fun_prod _ fun j _ => ?_
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA (s j)) (t j)

theorem analytic_act (hA : AnalyticAt ℂ A x) (v : Rows r k → ℂ) :
    AnalyticAt ℂ (fun t => (power k (A t)).mulVec v) x := by
  refine analyticAt_pi_iff.mpr fun s => Finset.analyticAt_fun_sum _ fun t _ => ?_
  exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analytic_power hA k) s) t).fun_mul analyticAt_const

private theorem first_power (hA : AnalyticAt ℂ A x) (hx : A x = 1)
    (hd : ∀ i j, a i < a j - 1 → deriv (fun t => A t i j) x = 0)
    {s t : Rows r k} (hs : level a s < level a t - 1) :
    deriv (fun z => power k (A z) s t) x = 0 := by
  have hj (j) : Jet (fun z => A z (s j) (t j)) x (a (t j)-a (s j)) := by
    refine ⟨analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA _) _,fun h => ?_,fun h => hd _ _ (by omega)⟩
    rw [hx,one_apply,if_neg (show s j ≠ t j by intro he; simp [he] at h)]
  apply (Jet.prod hj Finset.univ).first
  rw [Finset.sum_sub_distrib]
  change 1 < level a t - level a s
  omega

theorem first_act (hA : AnalyticAt ℂ A x) (hx : A x = 1)
    (hd : ∀ i j, a i < a j - 1 → deriv (fun t => A t i j) x = 0)
    (hv : OnLevel a L v) (s : Rows r k) (hs : level a s < L - 1) :
    deriv (fun t => (power k (A t)).mulVec v s) x = 0 := by
  have ha (t) := (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analytic_power hA k) s) t).differentiableAt
  change deriv (fun z => ∑ t, power k (A z) s t * v t) x = 0
  rw [deriv_fun_sum (fun t _ => (ha t).mul_const _)]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [deriv_mul_const (ha t)]
  by_cases ht : level a t = L
  · rw [first_power hA hx hd (by rwa [ht] : level a s < level a t - 1),zero_mul]
  rw [hv t ht,mul_zero]

end
end ZilberPink.Coordinates.HodgeMinors
