import ZilberPink.TotalFamilyVelocity
import ZilberPink.TotalFamilyBranch

/-! The de Rham representative of the parameter displacement is
single-valued across all continued branches. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

def flat (U F : E × ℂ → Mat r) (p : E × ℂ) := (U p)⁻¹ * F p

theorem analytic_flat (h : Branch H U (s,z)) (hr : H.Regular s) (hf : AnalyticAt ℂ F (s,z)) :
    AnalyticAt ℂ (flat U F) (s,z) :=
  (analytic_inv_family h.1 (h.det hr)).fun_mul hf

theorem det_flat {X Y : Mat r} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : (X⁻¹*Y).det ≠ 0 := by
  rw [det_mul]
  exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hx)).ne_zero hy

theorem velocity_mul_const {B : E → Mat r} (hb : AnalyticAt ℂ B s) {D : Mat r} (hd : D.det ≠ 0) (v : E) :
    velocity (fun y => B y * D) v s = velocity B v s := by
  rw [velocity,velocity,directional_mul hb.differentiableAt (differentiableAt_const D)]
  simp [Matrix.mul_inv_rev,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

theorem velocity_flat {B C : E → Mat r} (hb : AnalyticAt ℂ B s) (hc : AnalyticAt ℂ C s)
    (hd : (B s).det ≠ 0) (he : (C s).det ≠ 0) (v : E) :
    velocity (fun y => (B y)⁻¹ * C y) v s =
      (B s)⁻¹ * (velocity C v s - velocity B v s) * B s := by
  have h := isUnit_iff_ne_zero.mpr hd
  rw [velocity,directional_mul (analytic_inv_family hb hd).differentiableAt hc.differentiableAt,directional_inv hb hd]
  simp only [velocity,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ h,sub_eq_add_neg,
    add_mul,mul_add,neg_mul,mul_neg,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]

def branch (H : BoundaryFamily.Data E r) (p : E × ℂ) := Classical.epsilon fun U => Branch H U p

def drift (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r) (s v : E) (z : ℂ) :=
  velocity F (v,0) (s,z) - velocity (branch H (s,z)) (v,0) (s,z)

theorem Branch.drift_eq (h : Branch H U (s,z)) (hr : H.Regular s) (ht : ReturnLevel H Γ s) (v : E) :
    drift H F s v z = velocity F (v,0) (s,z) - velocity U (v,0) (s,z) := by
  have hb : Branch H (branch H (s,z)) (s,z) := Classical.epsilon_spec (show ∃ V, Branch H V (s,z) from ⟨U,h⟩)
  obtain ⟨e,_,he⟩ := h.change hb hr ht
  have he' : branch H (s,z) =ᶠ[𝓝 (s,z)] fun p => U p * e.l := he
  rw [drift,velocity_congr he',velocity_mul_const h.1 e.det_left_ne_zero]

theorem Branch.displaced (h : Branch H U (s,z)) (hr : H.Regular s) (ht : ReturnLevel H Γ s)
    (hf : AnalyticAt ℂ F (s,z)) (hd : (F (s,z)).det ≠ 0) (v : E) :
    velocity (flat U F) (v,0) (s,z) = (U (s,z))⁻¹ * drift H F s v z * U (s,z) := by
  rw [h.drift_eq hr ht]
  exact velocity_flat h.1 hf (h.det hr) hd _

theorem Branch.analytic_drift (h : Branch H U (s,z)) (hr : H.Regular s) (ht : ReturnLevel H Γ s)
    (hf : AnalyticAt ℂ F (s,z)) (hd : (F (s,z)).det ≠ 0) (v : E) : AnalyticAt ℂ (drift H F s v) z := by
  have hi : AnalyticAt ℂ (fun t => (s,t)) z := analyticAt_const.prod analyticAt_id
  have ha := (analytic_velocity hf hd (v,0)).sub (analytic_velocity h.1 (h.det hr) (v,0))
  apply (ha.comp_of_eq hi rfl).congr
  filter_upwards [hi.continuousAt.eventually h.near] with y hy
  exact (hy.drift_eq hr ht v).symm

theorem deriv_space {B : E × ℂ → Mat r} (hb : AnalyticAt ℂ B (s,z)) :
    HasDerivAt (fun t => B (s,t)) (fderiv ℂ B (s,z) (0,1)) z :=
  hb.differentiableAt.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z s).prodMk (hasDerivAt_id' z))

end
end ZilberPink.Fuchsian.TotalFamily
