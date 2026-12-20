import ZilberPink.RealizedFamilyHorizontal
import ZilberPink.FirstMonodromyMixed
import ZilberPink.FirstMonodromyTransfer
import ZilberPink.HiggsGermConnection

/-! The derivative of a filtration frame in flat coordinates. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {a : Fin r → ℤ} {B C : E → Mat r} {x : E}

def velocity (B : E → Mat r) (v x : E) := fderiv ℂ B x v * (B x)⁻¹

theorem analytic_velocity (h : AnalyticAt ℂ B x) (hd : (B x).det ≠ 0) (v : E) :
    AnalyticAt ℂ (velocity B v) x :=
  (((ContinuousLinearMap.apply ℂ (Mat r) v).analyticAt _).comp h.fderiv).fun_mul (analytic_inv_family h hd)

theorem velocity_congr (h : B =ᶠ[𝓝 x] C) (v : E) : velocity B v x = velocity C v x := by
  rw [velocity,velocity,h.fderiv_eq,h.self_of_nhds]

theorem velocity_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {b : Y} {g : Y → E}
    (h : DifferentiableAt ℂ B (g b)) (hg : DifferentiableAt ℂ g b) (v : Y) :
    velocity (B ∘ g) v b = velocity B (fderiv ℂ g b v) (g b) := by
  exact congrArg (· * (B (g b))⁻¹) (DFunLike.congr_fun (fderiv_comp b h hg) v)

theorem velocity_add (B : E → Mat r) (v w x : E) :
    velocity B (v+w) x = velocity B v x + velocity B w x := by
  simp only [velocity,map_add,add_mul]

theorem velocity_smul (B : E → Mat r) (c : ℂ) (v x : E) :
    velocity B (c • v) x = c • velocity B v x := by simp only [velocity,map_smul,smul_mul_assoc]

theorem directional_mul (hb : DifferentiableAt ℂ B x) (hc : DifferentiableAt ℂ C x) (v : E) :
    fderiv ℂ (fun y => B y * C y) x v = B x * fderiv ℂ C x v + fderiv ℂ B x v * C x := by
  exact DFunLike.congr_fun (fderiv_mul' hb hc) v

theorem directional_inv (hb : AnalyticAt ℂ B x) (hd : (B x).det ≠ 0) (v : E) :
    fderiv ℂ (fun y => (B y)⁻¹) x v = -(B x)⁻¹ * fderiv ℂ B x v * (B x)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  let T := hu.unit
  have he : (↑T⁻¹ : Mat r) = (B x)⁻¹ := (Matrix.inv_eq_right_inv T.val_inv).symm
  have hh := (hasFDerivAt_ringInverse (𝕜 := ℂ) T).comp x hb.differentiableAt.hasFDerivAt
  have ht := DFunLike.congr_fun hh.fderiv v
  change fderiv ℂ (fun y => Ring.inverse (B y)) x v = -((↑T⁻¹ : Mat r) * fderiv ℂ B x v * (↑T⁻¹ : Mat r)) at ht
  simpa only [he,neg_mul,Matrix.nonsing_inv_eq_ringInverse] using ht

theorem velocity_const_mul (hb : AnalyticAt ℂ B x) (D : Mat r) (v : E) :
    velocity (fun y => D * B y) v x = D * velocity B v x * D⁻¹ := by
  rw [velocity,velocity,directional_mul (differentiableAt_const D) hb.differentiableAt]
  simp [Matrix.mul_inv_rev,mul_assoc]

theorem velocity_mem_iff (hd : (B x).det ≠ 0) (v : E) (m : ℤ) :
    velocity B v x ∈ endFiltration a (B x) m ↔ ∀ i j, a i < a j + m →
    ((B x)⁻¹ * fderiv ℂ B x v) i j = 0 := by
  rw [mem_endFiltration_iff hd]
  change (∀ i j, a i < a j + m → ((B x)⁻¹ * (fderiv ℂ B x v * (B x)⁻¹) * B x) i j = 0) ↔ _
  simp only [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one]

theorem directional_entry (h : DifferentiableAt ℂ B x) (v : E) (i j : Fin r) :
    fderiv ℂ B x v i j = fderiv ℂ (fun y => B y i j) x v :=
  (DFunLike.congr_fun ((LogDegree.entry i j).hasFDerivAt.comp x h.hasFDerivAt).fderiv v).symm

end
end ZilberPink.Fuchsian.TotalFamily
