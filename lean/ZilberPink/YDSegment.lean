import ZilberPink.YDDisk
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Integrating from a point to the midpoint

For each fixed endpoint, only the first half of the
segment is needed. The affine change of variables then
has inverse Jacobian at most four.
-/

namespace ZilberPink.Energy.Disk

open Filter Set MeasureTheory

noncomputable section

variable (D : Disk) {f g : ℂ → ℝ}

def link (x y : ℂ) (t : ℝ) : ℂ := t • y + (1-t) • x

theorem link_mid (x y : ℂ) : link x y (1/2) = link y x (1/2) := by
  unfold link
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num, add_comm]

theorem link_mem {x y : ℂ} (hx : x ∈ D.region) (hy : y ∈ D.region) {t : ℝ} (ht : t ∈ Icc 0 (1/2)) :
    link x y t ∈ D.region :=
  convex_closedBall _ _ hy hx ht.1 (by linarith [ht.2]) (by ring)

theorem area_link (hg : IntegrableOn g D.region) (hn : ∀ x ∈ D.region, 0 ≤ g x)
    {y : ℂ} (hy : y ∈ D.region) {t : ℝ} (ht : t ∈ Icc 0 (1/2)) :
    (∫ x, g (link x y t) ∂D.prob) ≤ 4 * ∫ x, g x ∂D.prob := by
  have h : 0 < 1-t := by linarith [ht.2]
  let G := D.region.indicator g
  have hi : Integrable G := hg.integrable_indicator D.measurable
  have hG : ∀ x, 0 ≤ G x := fun x => Set.indicator_nonneg hn x
  have hm : (∫ x in D.region, g (link x y t)) ≤ 4 * ∫ x in D.region, g x := calc
    _ = ∫ x in D.region, G (link x y t) := setIntegral_congr_fun D.measurable
      fun _ hx => (Set.indicator_of_mem (D.link_mem hx hy ht) _).symm
    _ ≤ ∫ x, G (link x y t) := setIntegral_le_integral
      ((hi.comp_add_left (t • y)).comp_smul h.ne') (.of_forall fun _ => hG _)
    _ = ((1-t)^2)⁻¹ * ∫ x in D.region, g x := by
      unfold link
      rw [Measure.integral_comp_smul_of_nonneg volume (fun z => G (t • y + z)) (1-t) (hR := h.le),
        Complex.finrank_real_complex, integral_add_left_eq_self, smul_eq_mul,
        show G = D.region.indicator g from rfl, integral_indicator D.measurable]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg D.measurable hn)
      rw [← one_div, div_le_iff₀ (sq_pos_of_pos h)]
      nlinarith [ht.2]
  simp only [D.integral_prob]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr D.area_pos.le)

theorem hasDerivAt_link (x y : ℂ) (t : ℝ) : HasDerivAt (link x y) (y-x) t := by
  have h := ((hasDerivAt_id t).smul_const y).add (((hasDerivAt_id t).const_sub 1).smul_const x)
  simpa only [one_smul, neg_smul, sub_eq_add_neg] using h

def gap (f : ℂ → ℝ) (x y : ℂ) : ℝ := |f (link x y (1/2)) - f x|

theorem gap_le (hf : ∀ z ∈ D.region, DifferentiableAt ℝ f z)
    (hg : ContinuousOn g D.region) (hb : ∀ z ∈ D.region, ‖fderiv ℝ f z‖ ≤ g z)
    {x y : ℂ} (hx : x ∈ D.region) (hy : y ∈ D.region) :
    gap f x y ≤ 2 * D.radius * ∫ t in Icc (0 : ℝ) (1/2), g (link x y t) := by
  let F := f ∘ link x y
  have hd := hasDerivAt_link x y
  have hF (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : HasDerivAt F (fderiv ℝ f (link x y t) (y-x)) t :=
    (hf _ (D.link_mem hx hy ht)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hc : ContinuousOn F (Icc 0 (1/2)) := fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun t => 2 * D.radius * g (link x y t)) (Icc 0 (1/2)) :=
    continuousOn_const.mul (hg.comp (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun _ ht => D.link_mem hx hy ht))
  have hxy : ‖y-x‖ ≤ 2 * D.radius := by
    rw [← dist_eq_norm]
    change dist x D.center ≤ D.radius at hx
    change dist y D.center ≤ D.radius at hy
    linarith [dist_triangle_right y x D.center]
  have hnorm (t : ℝ) (ht : t ∈ Ioo 0 (1/2)) : ‖deriv F t‖ ≤ 2 * D.radius * g (link x y t) := by
    rw [(hF _ (Ioo_subset_Icc_self ht)).deriv, mul_comm]
    have hb := hb _ (D.link_mem hx hy (Ioo_subset_Icc_self ht))
    exact ((fderiv ℝ f (link x y t)).le_opNorm _).trans
      (mul_le_mul hb hxy (norm_nonneg _) ((norm_nonneg _).trans hb))
  have h₀ : (0 : ℝ) ≤ 1/2 := by norm_num
  have he := norm_sub_le_integral_of_norm_deriv_le_of_le h₀ hc
    (fun _ ht => (hF _ (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (.of_forall hnorm) (hh.intervalIntegrable_of_Icc h₀)
  rw [intervalIntegral.integral_of_le h₀, ← integral_Icc_eq_integral_Ioc, integral_const_mul] at he
  simpa only [F, Function.comp_apply, show link x y 0 = x by simp [link], Real.norm_eq_abs] using he

end
end ZilberPink.Energy.Disk
