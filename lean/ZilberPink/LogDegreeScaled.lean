import ZilberPink.LogDegreeGauge
import ZilberPink.LogDegreeInfinity

/-!
# Connection orders at infinity in a split frame
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Matrix Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A K C : ℂ → Mat r} {L : Mat r} {a : Fin r → ℤ}

private theorem scaled_identity {t : ℂ} (hn : t ≠ 0) (hk : (K t).det ≠ 0) (ha : DifferentiableAt ℂ K t)
    (he : C =ᶠ[𝓝 t] fun u => K u * scale a u)
    (hd : HasDerivAt C ((t⁻¹ • L) * C t - C t * atInfinity A t) t) :
    t⁻¹ • (scale a t * A t⁻¹) = (indices a - transport K L 0 t) * scale a t := by
  have hh := ((ha.hasDerivAt.fun_mul (deriv_scale a hn)).congr_of_eventuallyEq he).unique hd
  rw [he.self_of_nhds,atInfinity] at hh
  have h₀ := congrArg (fun X => t • ((K t)⁻¹ * X)) hh
  have ht : t * (t^2)⁻¹ = t⁻¹ := by field_simp
  simp only [mul_add,smul_add,mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    mul_inv_cancel₀ hn,ht,one_smul,neg_smul,mul_neg,sub_neg_eq_add,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hk)] at h₀
  simp only [transport,sub_zero,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_assoc]
  have h₁ : t⁻¹ • (scale a t * A t⁻¹) = t • ((K t)⁻¹ * (deriv K t * scale a t)) +
      indices a * scale a t - (K t)⁻¹ * (L * (K t * scale a t)) := eq_sub_of_add_eq' h₀.symm
  rw [h₁]
  abel

theorem scaled_leading (h : ResidueFrame (atInfinity A) 0 C L)
    (he : C =ᶠ[𝓝[≠] 0] fun t => K t * scale a t) (ha : AnalyticAt ℂ K 0) (hn : (K 0).det ≠ 0) (i j) :
    Leading (fun t => A t i j) (1+a j-a i) (fun t => (indices a-transport K L 0 t) i j) := by
  have hne : ∀ᶠ t in 𝓝 (0:ℂ), (K t).det ≠ 0 := by
    open scoped Matrix.Norms.Elementwise in
      exact (PlaneBundle.analytic_det (analyticAt_pi_iff.mpr fun i =>
        analyticAt_pi_iff.mpr fun j => analytic_entry ha i j)).continuousAt.eventually_ne hn
  have hh := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  filter_upwards [h.eqn,self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds,
    hne.filter_mono nhdsWithin_le_nhds,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with t hd ht hh hk hb
  have h₀ : t ≠ 0 := ht
  have hv : C =ᶠ[𝓝 t] fun u => K u * scale a u :=
    (hh.and (eventually_ne_nhds h₀)).mono fun _ h => h.1 h.2
  have hd' := hd.2
  rw [sub_zero] at hd'
  have hu := congrArg (fun X : Mat r => X i j) (scaled_identity h₀ hk hb.differentiableAt hv hd')
  simp only [scale,Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_diagonal] at hu
  rw [zpow_sub₀ h₀,zpow_add₀ h₀,zpow_one]
  field_simp [h₀,zpow_ne_zero _ h₀] at hu ⊢
  linear_combination hu

end
end ZilberPink.Coordinates.LogDegree
