import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Analytic.Constructions
import ZilberPink.WeierstrassDefs

/-!
# Localization of the roots of a Weierstrass polynomial

As the lower coefficients tend to zero, every root tends to zero.
This makes an equation on a product neighborhood usable at every
root, including when roots coincide.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Set Filter
open scoped Topology NNReal

noncomputable section

variable {m : ℕ}

def lowerPoly (c : Vec m) : Polynomial ℂ :=
  ∑ i : Fin m, Polynomial.monomial (i : ℕ) (c i)

def monicPoly (c : Vec m) : Polynomial ℂ := lowerPoly c + Polynomial.X ^ m

@[simp] theorem eval_lowerPoly (c : Vec m) (z : ℂ) :
    (lowerPoly c).eval z = lower c z := by
  simp [lowerPoly, lower, Polynomial.eval_finsetSum]

@[simp] theorem eval_monicPoly (c : Vec m) (z : ℂ) :
    (monicPoly c).eval z = monic c z := by
  simp [monicPoly, monic]

theorem lowerPoly_coeff (c : Vec m) (k : ℕ) :
    (lowerPoly c).coeff k = if h : k < m then c ⟨k, h⟩ else 0 := by
  simp only [lowerPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases h : k < m
  · rw [dif_pos h, Finset.sum_eq_single (⟨k, h⟩ : Fin m)]
    · simp
    · intro i _ hi
      simp [show i.val ≠ k from fun e => hi (Fin.ext e)]
    · simp
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)

theorem natDegree_lowerPoly_le (c : Vec m) : (lowerPoly c).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [lowerPoly_coeff, dif_neg (not_lt_of_ge hk.le)]

theorem monicPoly_degree (c : Vec m) :
    (monicPoly c).Monic ∧ (monicPoly c).natDegree = m := by
  have he : (monicPoly c).coeff m = 1 := by simp [monicPoly, lowerPoly_coeff]
  have hl : (monicPoly c).natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (natDegree_lowerPoly_le c) (by simp))
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hl he,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hl (he ▸ one_ne_zero)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : E → Vec m} {x : E}

theorem analytic_lowerPoly_coeff (hc : AnalyticAt ℂ c x) (k : ℕ) :
    AnalyticAt ℂ (fun t => (lowerPoly (c t)).coeff k) x := by
  simp_rw [lowerPoly_coeff]
  by_cases h : k < m
  · simpa only [dif_pos h] using analyticAt_pi_iff.mp hc ⟨k, h⟩
  · simp only [dif_neg h]
    exact analyticAt_const

theorem analytic_monicPoly_coeff (hc : AnalyticAt ℂ c x) (k : ℕ) :
    AnalyticAt ℂ (fun t => (monicPoly (c t)).coeff k) x := by
  simp only [monicPoly, Polynomial.coeff_add]
  exact (analytic_lowerPoly_coeff hc k).add analyticAt_const

theorem roots_bounded_near (hc : AnalyticAt ℂ c x) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z, monic (c y) z = 0 → z ∈ K := by
  let S := Finset.range m
  let a := fun y i => ‖(monicPoly (c y)).coeff i‖₊
  let C := S.sup (a x) + 1
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, a y i < C := by
    apply (eventually_all_finset S).mpr
    intro i hi
    have hx : a x i < C := lt_of_le_of_lt (Finset.le_sup hi) (lt_add_one _)
    exact (analytic_monicPoly_coeff hc i).continuousAt.nnnorm.eventually_lt continuousAt_const hx
  refine ⟨Metric.closedBall 0 ((C + 1 : ℝ≥0) : ℝ), isCompact_closedBall _ _, ?_⟩
  filter_upwards [h] with y hy z hz
  obtain ⟨hp, hd⟩ := monicPoly_degree (c y)
  have hb : (monicPoly (c y)).cauchyBound ≤ C + 1 := by
    rw [Polynomial.cauchyBound, hd, hp.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add_left (Finset.sup_le fun i hi => (hy i hi).le) 1
  have hr : (monicPoly (c y)).IsRoot z := by simpa only [Polynomial.IsRoot.def, eval_monicPoly]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hr.norm_lt_cauchyBound hp.ne_zero).le.trans hb

theorem eventually_all_roots (hc : AnalyticAt ℂ c x) (h₀ : c x = 0) {P : E × ℂ → Prop}
    (he : ∀ᶠ t in 𝓝 (x, 0), P t) :
    ∀ᶠ y in 𝓝 x, ∀ z, monic (c y) z = 0 → P (y, z) := by
  obtain ⟨K, hK, hb⟩ := roots_bounded_near hc
  have ha : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, monic (c y) z = 0 → P (y, z) := by
    apply hK.eventually_forall_of_forall_eventually
    intro z _
    by_cases hz : z = 0
    · subst z
      exact he.mono fun _ h _ => h
    have hn : monic (c x) z ≠ 0 := by simpa [h₀] using pow_ne_zero m hz
    have hd : ContinuousAt (fun t : E × ℂ => monic (c t.1) t.2) (x, z) := by
      have ha : AnalyticAt ℂ (fun t : E × ℂ => c t.1) (x, z) := hc.comp analyticAt_fst
      exact ((Finset.analyticAt_fun_sum Finset.univ (fun i _ =>
        (analyticAt_pi_iff.mp ha i).mul (analyticAt_snd.pow i.val))).add (analyticAt_snd.pow m)).continuousAt
    exact (hd.eventually_ne hn).mono fun _ h h' => (h h').elim
  exact (ha.and hb).mono fun _ h z hz => h.1 z (h.2 z hz) hz

end
end ZilberPink.Coordinates.Weierstrass
