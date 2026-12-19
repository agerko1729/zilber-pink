import ZilberPink.LegendreRotate

/-!
# Only integral translations by a unit occur between the two elliptic charts
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

private theorem impossible_quadratic (c : ℂ) (h : ∀ z ∈ upper, tau z ^ 2 + c*tau z + 1 = 0) : False := by
  have hh (z : ℂ) (hz : z ∈ upper) : 2*tau z + c = 0 := by
    have hd := (analytic_tau (cut_nonreal hz.ne')).differentiableAt.hasDerivAt
    have he : (fun t => tau t ^ 2 + c * tau t + 1) =ᶠ[𝓝 z] (fun _ => 0) :=
      (open_upper.eventually_mem hz).mono h
    have hu := (((hd.pow 2).add (hd.const_mul c)).add_const 1).deriv
    change deriv (fun t => tau t ^ 2 + c * tau t + 1) z = _ at hu
    rw [he.deriv_eq,deriv_const] at hu
    have ha : (2*tau z+c) * deriv tau z = 0 := by
      norm_num at hu
      linear_combination -hu
    exact (mul_eq_zero.mp ha).resolve_right (tau_deriv_ne (cut_nonreal hz.ne'))
  have hz : Complex.I ∈ upper := (by simp [upper])
  have he : tau =ᶠ[𝓝 Complex.I] (fun _ => -c/2) := by
    filter_upwards [open_upper.mem_nhds hz] with z h'
    linear_combination (1/2:ℂ) * hh z h'
  exact tau_deriv_ne (cut_nonreal hz.ne') (he.deriv_eq.trans (deriv_const _ _))

theorem translation_integral : translation = 1 ∨ translation = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [one_pow,← sub_eq_zero]
  by_contra h
  exact impossible_quadratic _ (fun _ hz => (mul_eq_zero.mp (translation_relation hz)).resolve_left h)

def unit : ℤ := if translation = 1 then 1 else -1

theorem unit_cast : (unit:ℂ) = translation := by
  rcases translation_integral with h | h <;> norm_num [unit,h]
end
end ZilberPink.Legendre
