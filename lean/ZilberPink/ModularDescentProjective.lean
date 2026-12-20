import ZilberPink.ModularDescentContinue
import ZilberPink.LogDegreeGauge

/-!
# Rank-two systems with identical nonconstant projective solutions
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Matrix Coordinates Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {D : Set ℂ} {A B U V : ℂ → Mat 2} {x : D} {b : ℂ → ℂ}

private def cross (U V : Mat 2) := U 1 0 * V 1 1 - U 1 1 * V 1 0

private theorem cross_mul (U V M : Mat 2) : cross (U * M) (V * M) = M.det * cross U V := by
  simp only [cross,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring

private theorem lower_ne (U : Mat 2) (hd : U.det ≠ 0) (hb : U 1 0 = 0) : U 1 1 ≠ 0 :=
  fun h => hd (by rw [det_fin_two,h,hb,mul_zero,mul_zero,sub_self])

private theorem scalar_of_fixed {W : Mat 2} {z : ℂ} (hc : ContinuousAt b z) (h₀ : b z = 0)
    (hn : ∃ᶠ t in 𝓝 z, b t ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, b t * (W 0 1 * b t + W 0 0 - W 1 1) - W 1 0 = 0) :
    W = W 0 0 • (1 : Mat 2) := by
  have he := h.self_of_nhds
  rw [h₀,zero_mul,zero_sub,neg_eq_zero] at he
  have hh := (hn.and_eventually h).mono fun t ht => show W 0 1 * b t + W 0 0 - W 1 1 = 0 from
    (mul_eq_zero.mp (by simpa only [he,sub_zero] using ht.2)).resolve_left ht.1
  have ha : W 0 0 = W 1 1 := by
    by_contra! ne
    have hu : ContinuousAt (fun t => W 0 1 * b t + W 0 0 - W 1 1) z :=
      ((continuousAt_const.mul hc).add continuousAt_const).sub continuousAt_const
    apply hh
    exact hu.eventually_ne (by simp only [h₀,mul_zero,zero_add,sub_ne_zero];exact ne)
  obtain ⟨t,ht,hw⟩ := (hn.and_eventually h).exists
  rw [he,ha,add_sub_cancel_right,sub_zero] at hw
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left ht)).resolve_right ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [he,ha,hb]

theorem scalar_of_ratio {W : Mat 2} {z : ℂ} (hc : ContinuousAt b z) (h₀ : b z = 0)
    (hn : ∃ᶠ t in 𝓝 z, b t ≠ 0)
    (h : ∀ᶠ t in 𝓝 z, b t * (W 0 1 * b t + W 0 0 - W 1 1) - W 1 0 = 0) :
    W = W 0 0 • (1 : Mat 2) :=
  scalar_of_fixed hc h₀ hn h

theorem projective_trace_norm (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) (γ : Path x x)
    (hu : ∀ᶠ t in 𝓝 x.val, LinearAt A U t) (hv : ∀ᶠ t in 𝓝 x.val, LinearAt B V t)
    (hd : (U x.val).det ≠ 0) (he : (V x.val).det ≠ 0)
    (hM : ‖(returnMatrix A γ (U x.val)).det‖ = 1) (hN : ‖(returnMatrix B γ (V x.val)).det‖ = 1)
    (hc : ContinuousAt b x.val) (h₀ : b x.val = 0) (hn : ∃ᶠ t in 𝓝 x.val, b t ≠ 0)
    (hU : ∀ᶠ t in 𝓝 x.val, U t 1 0 = -(U t 1 1 * b t))
    (hV : ∀ᶠ t in 𝓝 x.val, V t 1 0 = -(V t 1 1 * b t)) :
    ‖(returnMatrix B γ (V x.val)).trace‖ = ‖(returnMatrix A γ (U x.val)).trace‖ := by
  let M := returnMatrix A γ (U x.val)
  let N := returnMatrix B γ (V x.val)
  let W := N * M⁻¹
  change ‖M.det‖ = 1 at hM
  change ‖N.det‖ = 1 at hN
  have hm : M.det ≠ 0 := by intro h;rw [h,norm_zero] at hM;exact zero_ne_one hM
  have hw : W * M = N := by unfold W;rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),mul_one]
  have hf : ∀ᶠ t in 𝓝 x.val, cross (U t * M) (V t * N) = 0 := by
    apply return_preserves (f:=cross) ?_ ha hb γ hu hv hd he
    · filter_upwards [hU,hV] with t h h'
      rw [cross,h,h'];ring
    intro z G H a b
    exact ((LogDegree.analytic_entry a _ _).mul (LogDegree.analytic_entry b _ _)).sub
      ((LogDegree.analytic_entry a _ _).mul (LogDegree.analytic_entry b _ _))
  have hd' := (LogDegree.analytic_entry (analytic_of_linear hu) 1 1).continuousAt.eventually_ne
    (lower_ne _ hd (by rw [hU.self_of_nhds,h₀,mul_zero,neg_zero]))
  have he' := (LogDegree.analytic_entry (analytic_of_linear hv) 1 1).continuousAt.eventually_ne
    (lower_ne _ he (by rw [hV.self_of_nhds,h₀,mul_zero,neg_zero]))
  have hW : W = W 0 0 • (1 : Mat 2) := by
    apply scalar_of_fixed hc h₀ hn
    filter_upwards [hf,hU,hV,hd',he'] with t h h' h'' a b'
    rw [← hw,← mul_assoc,cross_mul] at h
    have ht := (mul_eq_zero.mp h).resolve_left hm
    simp only [cross,mul_apply,Fin.sum_univ_two,h',h''] at ht
    apply (mul_eq_zero.mp (show (U t 1 1 * V t 1 1) * _ = 0 by linear_combination ht)).resolve_left (mul_ne_zero a b')
  have hNM : N = W 0 0 • M := hw.symm.trans (by conv_lhs => rw [hW,smul_mul_assoc,one_mul])
  rw [hNM,det_smul,Fintype.card_fin,norm_mul,norm_pow,hM,mul_one] at hN
  have hh : ‖W 0 0‖ = 1 := by nlinarith only [hN,norm_nonneg (W 0 0)]
  change ‖N.trace‖ = ‖M.trace‖
  rw [hNM,trace_smul,norm_smul,hh,one_mul]

end
end ZilberPink.Fuchsian.Infinitesimal
