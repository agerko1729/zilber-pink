import Mathlib.NumberTheory.ModularForms.Discriminant

/-!
# Three quotients of the modular discriminant

Inversion and translation permute the functions h(z), g(z)
and g(z+1). The normalization is the one from η²⁴.
-/

namespace ZilberPink.Legendre.Delta

open Complex Set
noncomputable section

def disc (z : ℂ) : ℂ := ModularForm.eta z ^ 24

def h (z : ℂ) : ℂ := 4096 * disc (2 * z) / disc z

def g (z : ℂ) : ℂ := disc (z / 2) / disc z

variable {z : ℂ}

theorem disc_ne (hz : 0 < z.im) : disc z ≠ 0 :=
  pow_ne_zero _ (ModularForm.eta_ne_zero hz)

theorem analytic_disc (hz : 0 < z.im) : AnalyticAt ℂ disc z :=
  (DifferentiableOn.analyticAt (fun _ hw =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).differentiableWithinAt)
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).pow _

theorem disc_add_one (hz : 0 < z.im) : disc (z + 1) = disc z := by
  have he := congrFun ModularForm.discriminant_T_invariant (⟨z,hz⟩ : UpperHalfPlane)
  rw [ModularForm.SL_slash_apply,UpperHalfPlane.modular_T_smul] at he
  simpa [UpperHalfPlane.denom,ModularGroup.T,ModularForm.discriminant,disc,add_comm] using he

theorem disc_neg_inv (hz : 0 < z.im) : disc (-1/z) = z^12 * disc z := by
  have he := congrFun ModularForm.discriminant_S_invariant (⟨z,hz⟩ : UpperHalfPlane)
  rw [ModularForm.SL_slash_apply,UpperHalfPlane.modular_S_smul] at he
  have hu : disc (-1/z) / z^12 = disc z := by
    simpa [UpperHalfPlane.denom,ModularGroup.S,ModularForm.discriminant,disc,div_eq_mul_inv] using he
  exact ((div_eq_iff (pow_ne_zero _ (UpperHalfPlane.ne_zero ⟨z,hz⟩))).mp hu).trans (mul_comm _ _)

theorem add_one_pos (hz : 0 < z.im) : 0 < (z + 1).im := by simpa using hz

theorem neg_inv_pos (hz : 0 < z.im) : 0 < (-1/z).im := by
  simp [Complex.div_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero ⟨z,hz⟩))

theorem double_pos (hz : 0 < z.im) : 0 < (2 * z).im := by simpa using hz

theorem half_pos (hz : 0 < z.im) : 0 < (z / 2).im := by simpa using hz

theorem h_ne (hz : 0 < z.im) : h z ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (disc_ne (double_pos hz))) (disc_ne hz)

theorem g_ne (hz : 0 < z.im) : g z ≠ 0 :=
  div_ne_zero (disc_ne (half_pos hz)) (disc_ne hz)

theorem analytic_h (hz : 0 < z.im) : AnalyticAt ℂ h z :=
  (analyticAt_const.mul ((analytic_disc (double_pos hz)).comp (analyticAt_const.mul analyticAt_id))).div
    (analytic_disc hz) (disc_ne hz)

theorem analytic_g (hz : 0 < z.im) : AnalyticAt ℂ g z := by
  have ha : AnalyticAt ℂ (fun t : ℂ => t / 2) z := by fun_prop
  have hc : AnalyticAt ℂ (fun t : ℂ => disc (t / 2)) z := (analytic_disc (half_pos hz)).comp_of_eq ha rfl
  unfold g
  exact hc.div (analytic_disc hz) (disc_ne hz)

theorem h_add_one (hz : 0 < z.im) : h (z+1) = h z := by
  unfold h
  rw [show 2*(z+1) = (2*z+1)+1 by ring,disc_add_one (add_one_pos (double_pos hz)),
    disc_add_one (double_pos hz),disc_add_one hz]

theorem g_add_two (hz : 0 < z.im) : g (z+2) = g z := by
  unfold g
  rw [show (z+2)/2 = z/2+1 by ring,disc_add_one (half_pos hz),
    show z+2 = (z+1)+1 by ring,disc_add_one (add_one_pos hz),disc_add_one hz]

theorem h_neg_inv (hz : 0 < z.im) : h (-1/z) = g z := by
  have hn : z ≠ 0 := UpperHalfPlane.ne_zero ⟨z,hz⟩
  unfold h g
  rw [show 2*(-1/z) = -1/(z/2) by field_simp,disc_neg_inv (half_pos hz),disc_neg_inv hz]
  field_simp [disc_ne hz]
  ring

theorem g_neg_inv (hz : 0 < z.im) : g (-1/z) = h z := by
  rw [← h_neg_inv (neg_inv_pos hz)]
  simp

theorem h_sub_one (hz : 0 < z.im) : h (z-1) = h z := by
  rw [← h_add_one (z := z-1) (by simpa using hz),sub_add_cancel]

theorem g_sub_one (hz : 0 < z.im) : g (z-1) = g (z+1) := by
  rw [← g_add_two (z := z-1) (by simpa using hz),show z-1+2=z+1 by ring]

theorem g_neg_inv_add_one (hz : 0 < z.im) : g (-1/z+1) = g (z+1) := by
  have hu : 0 < (z-1).im := by simpa using hz
  have hn : z ≠ 0 := UpperHalfPlane.ne_zero ⟨z,hz⟩
  have hm : z-1 ≠ 0 := UpperHalfPlane.ne_zero ⟨z-1,hu⟩
  have he : -1/(-1/z+1) = -1/(z-1)-1 := by
    rw [show -1/z+1 = (z-1)/z by field_simp; ring]
    field_simp
    ring
  rw [← h_neg_inv (add_one_pos (neg_inv_pos hz)),he,h_sub_one (neg_inv_pos hu),h_neg_inv hu,g_sub_one hz]

end
end ZilberPink.Legendre.Delta
