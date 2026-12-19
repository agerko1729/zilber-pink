import ZilberPink.TowerGrowthLines

/-!
# Comparing the leading coefficient with a power along an unbounded sequence
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

variable {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)

def series (E : Finset ℕ) (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ i ∈ E, a i * (x:ℂ)^i

include hv

theorem vanishes {j m : ℤ} (h : j < m) :
    Tendsto (fun n => v n ^ j / v n ^ m) atTop (𝓝 0) := by
  refine ((tendsto_zpow_atTop_zero (sub_neg.mpr h)).comp hv).congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  exact zpow_sub₀ hn.ne' _ _

theorem leading (E : Finset ℕ) (a : ℕ → ℂ) (m : ℕ) (hm : ∀ j ∈ E, j < m) :
    Tendsto (fun n => series (insert m E) a (v n) / (v n:ℂ)^m) atTop (𝓝 (a m)) := by
  have hl (j : ℕ) (hj : j ∈ E) :
      Tendsto (fun n => a j * (v n:ℂ)^j / (v n:ℂ)^m) atTop (𝓝 0) := by
    have hr := vanishes hv (Int.ofNat_lt.mpr (hm j hj))
    have hh := ((Complex.continuous_ofReal.tendsto 0).comp hr).const_mul (a j)
    simpa only [Function.comp_def,zpow_natCast,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_zero,
      mul_zero,mul_div_assoc] using hh
  have ha := (tendsto_finsetSum E hl).const_add (a m)
  simp only [Finset.sum_const_zero,add_zero] at ha
  refine ha.congr' ?_
  filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
  have he : m ∉ E := fun h => (lt_irrefl _) (hm m h)
  have hx : (v n : ℂ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
  rw [series,Finset.sum_insert he,add_div,mul_div_cancel_right₀ _ hx,Finset.sum_div]
end
end ZilberPink.Coordinates.JointCusp.RayDegree
