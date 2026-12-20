import ZilberPink.TotalFamilyVelocity

/-! At a fiber with a horizontal filtration the derivative of its
infinitesimal deformation along the fiber lowers by at most one. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {a : Fin r → ℤ} {B C : E → Mat r} {x : E}

theorem directional_directional (h : AnalyticAt ℂ B x) (v w : E) :
    fderiv ℂ (fun y => fderiv ℂ B y v) x w = fderiv ℂ (fun y => fderiv ℂ B y w) x v := by
  have hd := h.fderiv.differentiableAt.hasFDerivAt
  have ha (v w : E) : fderiv ℂ (fun y => fderiv ℂ B y v) x w = fderiv ℂ (fderiv ℂ B) x w v :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℂ (Mat r) v).hasFDerivAt.comp x hd).fderiv w
  rw [ha,ha]
  exact second_derivative_symmetric_of_eventually
    (h.eventually_analyticAt.mono fun _ h => h.differentiableAt.hasFDerivAt) hd w v

theorem derivative_velocity (h : AnalyticAt ℂ B x) (hd : (B x).det ≠ 0) (v w : E) :
    (B x)⁻¹ * (fderiv ℂ (velocity B v) x w) * B x =
      fderiv ℂ (fun y => (B y)⁻¹ * fderiv ℂ B y w) x v := by
  have hb (v : E) : DifferentiableAt ℂ (fun y => fderiv ℂ B y v) x :=
    (((ContinuousLinearMap.apply ℂ (Mat r) v).analyticAt _).comp h.fderiv).differentiableAt
  have hi := (analytic_inv_family h hd).differentiableAt
  unfold velocity
  rw [directional_mul (hb _) hi,directional_mul hi (hb _),directional_directional h v w,
    directional_inv h hd,directional_inv h hd]
  simp only [mul_add,add_mul,mul_neg,neg_mul,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  exact add_comm _ _

theorem derivative_transverse (h : AnalyticAt ℂ B x) (hd : (B x).det ≠ 0) (v w : E) (m : ℤ)
    (hh : ∀ᶠ y in 𝓝 x, velocity B w y ∈ endFiltration a (B y) m) :
    fderiv ℂ (velocity B v) x w ∈ endFiltration a (B x) m := by
  let G := fun y => (B y)⁻¹ * fderiv ℂ B y w
  have hG : AnalyticAt ℂ G x := (analytic_inv_family h hd).fun_mul
    (((ContinuousLinearMap.apply ℂ (Mat r) w).analyticAt _).comp h.fderiv)
  apply (mem_endFiltration_iff hd m _).mpr
  intro i j hij
  change ((B x)⁻¹ * (fderiv ℂ (velocity B v) x w) * B x) i j = 0
  rw [derivative_velocity h hd]
  change fderiv ℂ G x v i j = 0
  have he : (fun y => G y i j) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hh,(continuous_id.matrix_det.continuousAt.comp h.continuousAt).eventually_ne hd] with t ht hn
    exact (velocity_mem_iff (B:=B) (x:=t) hn w m).mp ht i j hij
  rw [directional_entry hG.differentiableAt,he.fderiv_eq,fderiv_const_apply]
  rfl

end
end ZilberPink.Fuchsian.TotalFamily
