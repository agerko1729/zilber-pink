import ZilberPink.DirichletBochnerMaximum

/-!
# An explicit barrier outside a disk

Here a and R bound the squared distance to the center.
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Filter Set
open scoped Topology ContDiff
noncomputable section

def radiusSq (p z : ℂ) := (z.re-p.re)^2 + (z.im-p.im)^2

theorem radiusSq_eq (p z : ℂ) : radiusSq p z = dist z p ^ 2 := by
  rw [dist_eq_norm,Complex.sq_norm]
  simp only [radiusSq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two]

def barrier (p : ℂ) (a R b : ℝ) (z : ℂ) := (b*R^2/4) * (1/a - 1/radiusSq p z)

variable {p z : ℂ} {a R b : ℝ}

theorem smooth_radiusSq (p : ℂ) : ContDiff ℝ ∞ (radiusSq p) :=
  ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)

theorem d_radiusSq (p v z : ℂ) : D v (radiusSq p) z = 2 * ((z.re-p.re)*v.re + (z.im-p.im)*v.im) := by
  have hr := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const p.re).pow 2
  have hi := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const p.im).pow 2
  have ht := DFunLike.congr_fun (hr.add hi).fderiv v
  change D v (radiusSq p) z = _ at ht
  rw [ht]
  simp
  ring

theorem dd_radiusSq (p v z : ℂ) : D v (D v (radiusSq p)) z = 2 * (v.re^2 + v.im^2) := by
  have hr := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const p.re).mul_const v.re
  have hi := ((Complex.imCLM.hasFDerivAt (x := z)).sub_const p.im).mul_const v.im
  have h := DFunLike.congr_fun ((hr.add hi).const_mul 2).fderiv v
  rw [funext (d_radiusSq p v)]
  change D v (fun x => 2*((x.re-p.re)*v.re + (x.im-p.im)*v.im)) z = 2 * (v.re*v.re + v.im*v.im) at h
  simpa only [pow_two] using h

theorem smooth_barrier (hp : 0 < radiusSq p z) (a R b : ℝ) : Smooth (barrier p a R b) z := by
  filter_upwards [(smooth_radiusSq p).continuous.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
  exact contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.div (smooth_radiusSq p).contDiffAt hy.ne'))

theorem d_barrier (hp : 0 < radiusSq p z) (v : ℂ) :
    D v (barrier p a R b) z = (b*R^2/4) * (1/(radiusSq p z)^2) * D v (radiusSq p) z := by
  let q := radiusSq p z
  have ht := (((hasDerivAt_const q (1:ℝ)).fun_div (hasDerivAt_id' q) hp.ne').const_sub (1/a)).const_mul (b*R^2/4)
  have hd := DFunLike.congr_fun
    (ht.comp_hasFDerivAt z ((smooth_radiusSq p).differentiable (by simp) z).hasFDerivAt).fderiv v
  change D v (barrier p a R b) z = (b*R^2/4) * (-((0*q - 1*1)/q^2)) * D v (radiusSq p) z at hd
  rw [hd]
  ring

private theorem dd_barrier (hp : 0 < radiusSq p z) (v : ℂ) :
    D v (D v (barrier p a R b)) z = (b*R^2/4) *
      (D v (D v (radiusSq p)) z / (radiusSq p z)^2 - 2*(D v (radiusSq p) z)^2/(radiusSq p z)^3) := by
  let q := radiusSq p z
  let c := b*R^2/4
  have he : D v (barrier p a R b) =ᶠ[𝓝 z] fun y => c * (1/(radiusSq p y)^2) * D v (radiusSq p) y := by
    filter_upwards [(smooth_radiusSq p).continuous.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
    exact d_barrier hy v
  have ht : HasDerivAt (fun x : ℝ => c * (1/x^2)) (-2*c/q^3) q := by
    convert ((hasDerivAt_const q (1:ℝ)).fun_div ((hasDerivAt_id' q).fun_pow 2) (pow_ne_zero 2 hp.ne')).const_mul c using 1
    field_simp [show q ≠ 0 from hp.ne']
    ring
  have hh : Smooth (radiusSq p) z := .of_forall fun _ => (smooth_radiusSq p).contDiffAt
  have hd := DFunLike.congr_fun
    (((ht.comp_hasFDerivAt z hh.diff.hasFDerivAt).mul (hh.D v).diff.hasFDerivAt).congr_of_eventuallyEq he).fderiv v
  change D v (D v (barrier p a R b)) z = c*(1/q^2)*D v (D v (radiusSq p)) z +
    D v (radiusSq p) z * (-2*c/q^3 * D v (radiusSq p) z) at hd
  rw [hd]
  ring

theorem lap_barrier (hp : 0 < radiusSq p z) :
    Weak.lap (barrier p a R b) z = -(b * R^2 / (radiusSq p z)^2) := by
  change D 1 (D 1 _) z + D Complex.I (D Complex.I _) z = _
  rw [dd_barrier hp,dd_barrier hp,dd_radiusSq,dd_radiusSq,d_radiusSq,d_radiusSq]
  simp only [Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  field_simp
  unfold radiusSq
  ring

theorem speed_barrier (hp : 0 < radiusSq p z) :
    (D 1 (barrier p a R b) z)^2 + (D Complex.I (barrier p a R b) z)^2 = b^2 * R^4 / (4 * (radiusSq p z)^3) := by
  rw [d_barrier hp,d_barrier hp,d_radiusSq,d_radiusSq]
  simp only [Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  field_simp
  unfold radiusSq
  ring

theorem barrier_values (ha : 0 < a) (hb : 0 ≤ b) (h₁ : a ≤ radiusSq p z) (h₂ : radiusSq p z ≤ R) :
    0 ≤ barrier p a R b z ∧ barrier p a R b z ≤ (b*R^2/4) / a ∧ Weak.lap (barrier p a R b) z ≤ -b := by
  have hp := ha.trans_le h₁
  have hc : 0 ≤ b*R^2/4 := by positivity
  refine ⟨mul_nonneg hc (sub_nonneg.mpr (one_div_le_one_div_of_le ha h₁)),?_,?_⟩
  · rw [barrier,div_eq_mul_one_div (b*R^2/4)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc
  rw [lap_barrier hp,neg_le_neg_iff,le_div_iff₀ (sq_pos_of_pos hp)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ 2) hb

end
end ZilberPink.Energy.Dirichlet.TraceDistance
