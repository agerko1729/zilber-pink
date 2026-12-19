import ZilberPink.LegendrePatches
import ZilberPink.LegendreDerivative

/-!
# Holomorphic period coordinates on each of the three charts
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

theorem S_left (hz : z ∈ right.region) : S z ∈ left.region := by
  simpa only [region,mem_setOf_eq,S,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,
    zero_sub,neg_ne_zero,sub_neg] using hz

theorem domain_left (hz : z ∈ left.region) : z ∈ domain := by
  rcases hz with h | h
  · exact mem_domain.mpr (Or.inl (h.trans zero_lt_one))
  · exact mem_domain.mpr (Or.inr h)

theorem left_ne (hz : z ∈ left.region) : z ≠ 1 :=
  fun h => Complex.slitPlane_ne_zero (domain_left hz) (sub_eq_zero.mpr h.symm)

theorem T_left (hz : z ∈ left.region) : T z ∈ cut := by
  by_cases h : z.im = 0
  swap
  · exact cut_nonreal (T_im_ne h)
  have he : z = (z.re:ℂ) := Complex.ext rfl h
  have hl : z.re < 0 := Or.resolve_right hz (not_ne_iff.mpr h)
  have hr : (T z).re = z.re / (z.re - 1) := by
    rw [he,T,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
    rfl
  have h' : z.re - 1 < 0 := sub_neg.mpr (hl.trans zero_lt_one)
  apply mem_cut.mpr
  rw [hr]
  exact Or.inl ⟨div_pos_of_neg_of_neg hl h',(div_lt_one_of_neg h').mpr (sub_one_lt _)⟩

variable (i : Patch)

theorem lands (h : z ∈ i.region) : i.arg z ∈ cut := by
  cases i
  · exact h
  · exact T_left h
  · exact T_left (S_left h)

theorem analytic_arg (h : z ∈ i.region) : AnalyticAt ℂ i.arg z := by
  cases i
  · exact analyticAt_id
  · exact analytic_T (left_ne h)
  · exact (analytic_T (left_ne (S_left h))).comp analytic_S

def value := tau ∘ i.arg

theorem analytic_value (h : z ∈ i.region) : AnalyticAt ℂ i.value z :=
  (analytic_tau (i.lands h)).comp (i.analytic_arg h)

theorem positive_value (h : z ∈ i.region) : 0 < (i.value z).im := tau_upper (i.lands h).1 (i.lands h).2

end Patch
end
end ZilberPink.Legendre
