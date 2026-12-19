import ZilberPink.LegendreAutRational
import ZilberPink.LegendreExceptions

/-!
# Nontrivial diagonal matches give quadratic period slopes
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph

theorem RationalCorresponds.fixed {x : ℂ} {y : ℂ → ℂ} (h : RationalCorresponds x y)
    (hx : x ∉ twice) (ha : AnalyticAt ℂ y 0) (hy : y 0 = x) (hn : ¬ ∀ᶠ t in 𝓝 0, y t = x+t) :
    x ∈ exceptional := by
  let i := Patch.pick x
  have hi : x ∈ i.region := mem_pick hx
  have hp := i.positive_value hi
  obtain ⟨T,he⟩ := h
  rw [hy] at he
  have hg : Matches T.l (i.value x) (i.value x) := by simpa only [hy,add_zero] using he.self_of_nhds
  choose b hb using T.l_rat
  have hv : T.l 1 0 ≠ 0 := by
    intro hz
    have h₁ : (T.l 0 0 - T.l 1 1) * i.value x = - T.l 0 1 := by
      rw [Matches,hz,zero_mul,zero_add] at hg
      linear_combination hg
    have hd : T.l 0 0 = T.l 1 1 := by
      by_contra hne
      have hh : i.value x = (- T.l 0 1)/(T.l 0 0-T.l 1 1) := (eq_div_iff (sub_ne_zero.mpr hne)).mpr (by rwa [mul_comm])
      rw [hh,← hb,← hb,← hb,← Rat.cast_sub,← Rat.cast_neg,← Rat.cast_div] at hp
      exact lt_irrefl (0:ℝ) hp
    have h₀ : T.l 0 1 = 0 := by simpa [hd] using h₁.symm
    have h₂ : T.l 1 1 ≠ 0 := fun h => T.det_left_ne_zero (by simp [Matrix.det_fin_two,h,hz])
    have hl := (i.analytic_value hi).hasStrictDerivAt.eventually_left_inverse (i.deriv_value_ne hi)
    have ht : Tendsto y (𝓝 0) (𝓝 x) := by rw [← hy]; exact ha.continuousAt.tendsto
    apply hn
    filter_upwards [he,ht.eventually hl,(translate x).mp hl] with t h hh h'
    have h'' : i.value (x+t) = i.value (y t) := by
      apply mul_right_cancel₀ h₂
      change Matches T.l (i.value (x+t)) (i.value (y t)) at h
      rw [Matches,hz,h₀,hd,add_zero,zero_mul,zero_add,mul_comm (T.l 1 1)] at h
      exact h
    rw [h'',hh] at h'
    exact h'
  have hx' : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  refine ⟨hx'.1,hx'.2,(b 0 0-b 1 1)/b 1 0,b 0 1/b 1 0,?_⟩
  push_cast
  simp only [hb]
  unfold Matches at hg
  field_simp
  linear_combination -hg

end
end ZilberPink.Legendre
