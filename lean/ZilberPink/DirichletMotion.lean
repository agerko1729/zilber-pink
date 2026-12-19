import ZilberPink.DirichletTruncation
import ZilberPink.DirichletReal

/-!
# The Beltrami coefficient of a centered holomorphic motion

Smoothness in both real variables and holomorphic dependence
on the parameter imply holomorphic dependence of both spatial
Wirtinger derivatives.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set Dilatation
open scoped Topology

noncomputable section

variable {g : Point → ℂ} {t z : ℂ}

def coefficient (g : Point → ℂ) := W (bar Z) g * (W Z g)⁻¹

structure MotionGerm (g : Point → ℂ) (t z : ℂ) : Prop where
  smooth : Smooth g (t,z)
  initial : (fun x => g (t,x)) =ᶠ[𝓝 z] id
  holo : ∀ᶠ y in 𝓝 (t,z), DifferentiableAt ℂ (fun s => g (s,y.2)) y.1

theorem spatial_coeffs (h : Smooth g (t,z)) :
    let L := fderiv ℝ (fun x => g (t,x)) z
    W Z g (t,z) = 2 * linearCoeff L ∧ W (bar Z) g (t,z) = 2 * antiCoeff L := by
  rw [Z,bar_spa,W_spa h,W_spa h]
  simp only [W,D,hol,bar,neg_neg,Pi.add_apply,Pi.smul_apply,map_neg,smul_eq_mul,linearCoeff,antiCoeff]
  constructor <;> ring

namespace MotionGerm

variable (h : MotionGerm g t z)

include h in
theorem values : W Z g (t,z) = 2 ∧ W (bar Z) g (t,z) = 0 := by
  obtain ⟨ha,hb⟩ := spatial_coeffs h.smooth
  rw [ha,hb,h.initial.fderiv_eq,fderiv_id]
  norm_num [linearCoeff,antiCoeff]

include h in
theorem anti_zero : W (bar T) g =ᶠ[𝓝 (t,z)] fun _ => 0 := by
  filter_upwards [h.smooth.near,h.holo] with y hy hd
  rw [T,bar_par,W_par hy]
  have he := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  simp only [W,D,bar,hol,Pi.add_apply,Pi.smul_apply,neg_neg,he]
  change (fderiv ℂ _ _) 1 + Complex.I * (fderiv ℂ _ _) Complex.I = 0
  rw [show Complex.I = Complex.I • (1:ℂ) from (mul_one _).symm,map_smul]
  simp [smul_eq_mul,← mul_assoc]

include h in
theorem centered : Centered (coefficient g) (t,z) T := by
  have ha := h.smooth.W Z
  have hb := h.smooth.W (bar Z)
  have hn : W Z g (t,z) ≠ 0 := by rw [h.values.1]; norm_num
  refine ⟨hb.mul (ha.inv hn),?_,?_⟩
  · simp only [coefficient,Pi.mul_apply,h.values.2,zero_mul]
  filter_upwards [h.smooth.near,ha.at.continuousAt.eventually_ne hn,eventually_eventually_nhds.mpr h.anti_zero]
    with y hy hn he
  have hc (v : Point × Point) : W (bar T) (W v g) y = 0 := by
    rw [W_comm _ _ hy,W_congr _ he,W_const]
  rw [coefficient,W_mul _ (hy.W _) ((hy.W _).inv hn),hc,W_inv _ (hy.W _) hn,hc]
  simp

include h in
theorem geometry : ∀ᶠ y in 𝓝 (t,z),
    let L := fderiv ℝ (fun x => g (y.1,x)) y.2
    DifferentiableAt ℝ (fun x => g (y.1,x)) y.2 ∧ 0 < L.det ∧ antiCoeff L = coefficient g y * linearCoeff L := by
  have hp : ‖W (bar Z) g (t,z)‖ < ‖W Z g (t,z)‖ := by rw [h.values.1,h.values.2]; norm_num
  have hh := ((h.smooth.W (bar Z)).at.continuousAt.norm).eventually_lt (h.smooth.W Z).at.continuousAt.norm hp
  filter_upwards [h.smooth.near,hh] with y hy ht
  obtain ⟨ha,hb⟩ := spatial_coeffs hy
  let L := fderiv ℝ (fun x => g (y.1,x)) y.2
  have he : ‖antiCoeff L‖ < ‖linearCoeff L‖ := by
    rw [ha,hb,norm_mul,norm_mul] at ht
    exact lt_of_mul_lt_mul_left ht (norm_nonneg _)
  have hn : linearCoeff L ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt he)
  refine ⟨hy.spa.diff,?_,?_⟩
  · rw [det_coeff,sub_pos]
    exact pow_lt_pow_left₀ he (norm_nonneg _) (by norm_num)
  rw [coefficient,Pi.mul_apply,Pi.inv_apply,ha,hb]
  change antiCoeff L = 2 * antiCoeff L * (2 * linearCoeff L)⁻¹ * linearCoeff L
  field_simp

end MotionGerm

end
end ZilberPink.Energy.Dirichlet
