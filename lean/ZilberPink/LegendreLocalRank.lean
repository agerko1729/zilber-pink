import ZilberPink.LegendreDomains

/-!
# The period derivative is nonzero in all three charts
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

private theorem T_ne (h : z ∈ left.region) : deriv T z ≠ 0 := by
  rw [(T_deriv (left_ne h)).deriv]
  exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ (sub_ne_zero.mpr (left_ne h)))

variable (i : Patch) (h : z ∈ i.region)
include h

theorem deriv_arg_ne : deriv i.arg z ≠ 0 := by
  cases i
  · simp [arg]
  · exact T_ne h
  · have ht := (analytic_T (left_ne (S_left h))).differentiableAt.hasDerivAt
    have hs : HasDerivAt S (-1) z := (hasDerivAt_id z).const_sub 1
    change deriv (T ∘ S) z ≠ 0
    rw [(ht.comp z hs).deriv]
    exact mul_ne_zero (T_ne (S_left h)) (neg_ne_zero.mpr one_ne_zero)

theorem deriv_value_ne : deriv i.value z ≠ 0 := by
  rw [value,((analytic_tau (i.lands h)).differentiableAt.hasDerivAt.comp z
    (i.analytic_arg h).differentiableAt.hasDerivAt).deriv]
  exact mul_ne_zero (tau_deriv_ne (i.lands h)) (i.deriv_arg_ne h)

end Patch
end
end ZilberPink.Legendre
