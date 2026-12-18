import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Data.Complex.BigOperators
import ZilberPink.Base

/-!
# Differential inequality at a local minimum

On a complex line, centering the squared lengths adds only the
real part of a holomorphic function. A strict violation of the
differential inequality would give this real part a strict local
minimum, contradicting the minimum modulus principle.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {d k n : ℕ}

def sqLength (v : Vec k) : ℝ := ∑ i, Complex.normSq (v i)

@[simp] theorem sqLength_zero : sqLength (0 : Vec k) = 0 := by simp [sqLength]

theorem sqLength_nonneg (v : Vec k) : 0 ≤ sqLength v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sqLength_pos {v : Vec k} (h : v ≠ 0) : 0 < sqLength v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem continuous_sqLength : Continuous (sqLength (k := k)) :=
  continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

theorem sqLength_smul (z : ℂ) (v : Vec k) :
    sqLength (z • v) = Complex.normSq z * sqLength v := by
  simp only [sqLength, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

private noncomputable def cross (u v : Vec k) : ℂ := ∑ i, 2 * ((u i - v i) * star (v i))

private theorem sqLength_expand (u v : Vec k) :
    sqLength u = sqLength (u - v) + sqLength v + (cross u v).re := by
  simp only [sqLength, cross, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Complex.normSq_add (u i - v i) (v i)
  rw [sub_add_cancel] at h
  simpa [Complex.mul_re] using h

private theorem analyticAt_cross {F : ℂ → Vec k} (hF : AnalyticAt ℂ F 0) (v : Vec k) :
    AnalyticAt ℂ (fun t => cross (F t) v) 0 := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact analyticAt_const.fun_mul (((analyticAt_pi_iff.mp hF i).fun_sub analyticAt_const).fun_mul analyticAt_const)

private theorem no_strict_min_re {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, (g 0).re < (g z).re) : False := by
  let f := fun z => g z - g 0 + 1
  have hf : AnalyticAt ℂ f 0 := (hg.fun_sub analyticAt_const).fun_add analyticAt_const
  have h₀ : f 0 = 1 := by simp [f]
  have hmin : IsLocalMin (norm ∘ f) 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
    by_cases he : z = 0
    · rw [he]
    · have hlt := hz he
      have hh := Complex.re_le_norm (f z)
      change ‖f 0‖ ≤ ‖f z‖
      rw [h₀, norm_one]
      change (g z).re - (g 0).re + 1 ≤ ‖f z‖ at hh
      linarith
  have hconst := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    (hf.eventually_analyticAt.mono fun _ h => h.differentiableAt) hmin).resolve_right (by simp [h₀])
  obtain ⟨z, hz, he⟩ := (h.and (hconst.filter_mono nhdsWithin_le_nhds)).exists
  have heq : g z = g 0 := sub_left_inj.mp (add_right_cancel he)
  exact hz.ne' (congrArg Complex.re heq)

private theorem line_minimum {F : ℂ → Vec k} {A : ℂ → Vec n} {g : ℂ → ℂ} {ε : ℝ}
    (hF : AnalyticAt ℂ F 0) (hA : AnalyticAt ℂ A 0) (hg : AnalyticAt ℂ g 0)
    (h : IsLocalMin (fun t => sqLength (F t) - ε * sqLength (A t) + (g t).re) 0) :
    ε * sqLength (deriv A 0) ≤ sqLength (deriv F 0) := by
  by_contra! hn
  let H := fun z => cross (F z) (F 0) - (ε : ℂ) * cross (A z) (A 0) + g z
  have ha : AnalyticAt ℂ H 0 :=
    ((analyticAt_cross hF _).fun_sub (analyticAt_const.fun_mul (analyticAt_cross hA _))).fun_add hg
  have h₀ : H 0 = g 0 := by simp [H, cross]
  have hFt := (continuous_sqLength.tendsto _).comp hF.differentiableAt.hasDerivAt.tendsto_slope_zero
  have hAt := (continuous_sqLength.tendsto _).comp hA.differentiableAt.hasDerivAt.tendsto_slope_zero
  have hlt := hFt.eventually_lt (tendsto_const_nhds.mul hAt) hn
  apply no_strict_min_re ha
  filter_upwards [hlt, self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with z hl hz hm
  have hp : 0 < Complex.normSq z⁻¹ := Complex.normSq_pos.mpr (inv_ne_zero hz)
  have hd : sqLength (F z - F 0) < ε * sqLength (A z - A 0) := by
    simp only [Function.comp_apply, zero_add, sqLength_smul] at hl
    rw [mul_left_comm ε] at hl
    exact lt_of_mul_lt_mul_left hl hp.le
  rw [h₀]
  change (g 0).re < (cross (F z) (F 0) - (ε : ℂ) * cross (A z) (A 0) + g z).re
  rw [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  change sqLength (F 0) - ε * sqLength (A 0) + (g 0).re ≤
    sqLength (F z) - ε * sqLength (A z) + (g z).re at hm
  rw [sqLength_expand (F z) (F 0), sqLength_expand (A z) (A 0)] at hm
  linarith

/-- The Levi form at the minimum is nonnegative on every direction. -/
theorem leviMinimum_le {F : Vec d → Vec k} {A : Vec d → Vec n} {g : Vec d → ℂ} {ε : ℝ}
    (hF : AnalyticAt ℂ F 0) (hA : AnalyticAt ℂ A 0) (hg : AnalyticAt ℂ g 0)
    (h : IsLocalMin (fun t => sqLength (F t) - ε * sqLength (A t) + (g t).re) 0) (v : Vec d) :
    ε * sqLength (fderiv ℂ A 0 v) ≤ sqLength (fderiv ℂ F 0 v) := by
  let L := fun z : ℂ => z • v
  have hL : AnalyticAt ℂ L 0 := analyticAt_id.smul analyticAt_const
  have h₀ : L 0 = 0 := zero_smul ℂ v
  have hd : HasDerivAt L v 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hmin : IsLocalMin (fun z => sqLength ((F ∘ L) z) - ε * sqLength ((A ∘ L) z) + ((g ∘ L) z).re) 0 := by
    have ht : Tendsto L (𝓝 0) (𝓝 0) := h₀ ▸ hL.continuousAt.tendsto
    filter_upwards [ht.eventually h] with z hz
    simpa only [Function.comp_apply, h₀] using hz
  have he := line_minimum (hF.comp_of_eq hL h₀) (hA.comp_of_eq hL h₀) (hg.comp_of_eq hL h₀) hmin
  rwa [(hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).deriv,
    (hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm).deriv] at he

theorem injective_of_leviMinimum {F : Vec d → Vec k} {A : Vec d → Vec n} {g : Vec d → ℂ} {ε : ℝ}
    (he : 0 < ε) (hF : AnalyticAt ℂ F 0) (hA : AnalyticAt ℂ A 0) (hg : AnalyticAt ℂ g 0)
    (hi : Function.Injective (fderiv ℂ A 0))
    (h : IsLocalMin (fun t => sqLength (F t) - ε * sqLength (A t) + (g t).re) 0) :
    Function.Injective (fderiv ℂ F 0) := by
  intro u v huv
  by_contra hn
  have ha : fderiv ℂ A 0 (u - v) ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact hi.ne hn
  have hh := leviMinimum_le hF hA hg h (u - v)
  rw [show fderiv ℂ F 0 (u - v) = 0 by rw [map_sub, huv, sub_self], sqLength_zero] at hh
  exact (mul_pos he (sqLength_pos ha)).not_ge hh

end ZilberPink.Coordinates
