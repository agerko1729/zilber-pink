import ZilberPink.LegendreModularFiber
import ZilberPink.LegendreModularQuotient

/-!
# Permuting the punctures preserves the modular class of the period
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology
noncomputable section

def period (x : ℂ) : Space := classOf ((Patch.pick x).value x)

variable {x : ℂ}

private theorem tau_T (h : x.im ≠ 0) : classOf (tau (T x)) = classOf (tau x) := by
  have hp := tau_upper (cut_nonreal h).1 (cut_nonreal h).2
  rcases Delta.tau_T_or h with he | he
  · rw [he,classOf_add_one hp]
  rw [he,classOf_sub_one hp]

private theorem class_nonreal (i : Patch) (h : x.im ≠ 0) : classOf (i.value x) = classOf (tau x) := by
  cases i
  · rfl
  · exact tau_T h
  change classOf (tau (T (S x))) = classOf (tau x)
  rw [tau_T (by simpa [S_im] using h),tau_S (cut_nonreal h),
    classOf_neg_inv (tau_upper (cut_nonreal h).1 (cut_nonreal h).2)]

theorem period_eq (i : Patch) (hi : x ∈ i.region) (hx : x ≠ 0) (hx' : x ≠ 1) :
    period x = classOf (i.value x) := by
  by_cases h : Patch.pick x = i
  · rw [period,h]
  have he := Patch.overlap (Patch.covers hx hx') hi h
  exact (class_nonreal _ he).trans (class_nonreal i he).symm

theorem continuousAt_period (hx : x ≠ 0) (hx' : x ≠ 1) : ContinuousAt period x := by
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx hx'
  apply ((continuousAt_classOf (i.positive_value hi)).comp (i.analytic_value hi).continuousAt).congr_of_eventuallyEq
  filter_upwards [i.isOpen.mem_nhds hi,eventually_ne_nhds hx,eventually_ne_nhds hx'] with t ht h₀ h₁
  exact period_eq i ht h₀ h₁

theorem period_S (hx : x ≠ 0) (hx' : x ≠ 1) : period (S x) = period x := by
  have ha : ContinuousAt period (S x) := continuousAt_period (sub_ne_zero.mpr hx'.symm) (by simpa [S] using hx)
  apply tendsto_nhds_unique_of_frequently_eq (ha.comp analytic_S.continuousAt) (continuousAt_period hx hx')
  apply (Delta.frequently_nonreal x).mono
  intro t h
  unfold period
  rw [comp_apply,class_nonreal _ (by simpa [S_im] using h),class_nonreal _ h,tau_S (cut_nonreal h),
    classOf_neg_inv (tau_upper (cut_nonreal h).1 (cut_nonreal h).2)]

theorem period_T (hx : x ≠ 0) (hx' : x ≠ 1) : period (T x) = period x := by
  have ha : ContinuousAt period (T x) :=
    continuousAt_period (div_ne_zero hx (sub_ne_zero.mpr hx')) (Delta.T_ne_one hx')
  apply tendsto_nhds_unique_of_frequently_eq (ha.comp (analytic_T hx').continuousAt) (continuousAt_period hx hx')
  apply (Delta.frequently_nonreal x).mono
  intro t h
  unfold period
  rw [comp_apply,class_nonreal _ (T_im_ne h),class_nonreal _ h,tau_T h]

theorem period_of_jInvariant {y : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1)
    (he : jInvariant y = jInvariant x) : period y = period x := by
  have hs : S x ≠ 0 := sub_ne_zero.mpr hx'.symm
  have hs' : S x ≠ 1 := by simpa [S] using hx
  have hst {t : ℂ} (h : t ≠ 0) (h' : t ≠ 1) : period (S (T t)) = period t :=
    (period_S (div_ne_zero h (sub_ne_zero.mpr h')) (Delta.T_ne_one h')).trans (period_T h h')
  rcases jInvariant_fiber hx hx' hy hy' he with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact period_S hx hx'
  · exact period_T hx hx'
  · exact hst hx hx'
  · exact (period_T hs hs').trans (period_S hx hx')
  exact (hst hs hs').trans (period_S hx hx')

end
end ZilberPink.Legendre.Modular
