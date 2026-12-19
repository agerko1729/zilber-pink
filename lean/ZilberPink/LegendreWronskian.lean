import ZilberPink.LegendreConnected
import ZilberPink.LegendreODE
import ZilberPink.LegendreODEPositive
import ZilberPink.LegendrePfaff

/-!
# A nonvanishing weighted Wronskian for the complementary elliptic integrals
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def W (z : ℂ) := z*(1-z)*(deriv K z * K (1-z) + K z * deriv K (1-z))

theorem W_deriv {z : ℂ} (h : z ∈ cut) : HasDerivAt W 0 z := by
  have ha := (analytic_K h.1).differentiableAt.hasDerivAt
  have hb := (analytic_K h.2).differentiableAt.hasDerivAt
  have ha' := (hasDerivAt_deriv_K h.1).differentiableAt.hasDerivAt
  have hb' := (hasDerivAt_deriv_K h.2).differentiableAt.hasDerivAt
  have he := (hasDerivAt_id z).const_sub 1
  have hh := ((hasDerivAt_id z).mul he).mul ((ha'.mul (hb.comp z he)).add (ha.mul (hb'.comp z he)))
  apply hh.congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,id_eq]
  linear_combination K (1-z) * ode_K h.1 - K z * ode_K h.2

theorem W_eq {x y : ℂ} (hx : x ∈ cut) (hy : y ∈ cut) : W x = W y :=
  open_cut.is_const_of_deriv_eq_zero connected_cut (fun _ h => (W_deriv h).differentiableAt.differentiableWithinAt)
    (fun _ h => (W_deriv h).deriv) hx hy

theorem W_ne {z : ℂ} (hz : z ∈ cut) : W z ≠ 0 := by
  have he : W (1/2) = deriv K (1/2) * K (1/2) / 2 := by
    unfold W
    rw [show 1-(1/2:ℂ) = 1/2 by norm_num]
    ring
  rw [W_eq hz cut_half,he]
  have hn : deriv K (1/2) ≠ 0 := fun h => K_deriv_pos.ne' (congrArg Complex.re h)
  exact div_ne_zero (mul_ne_zero hn (K_ne cut_half.1)) two_ne_zero
end
end ZilberPink.Legendre
