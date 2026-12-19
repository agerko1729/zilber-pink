import ZilberPink.YDPoincare

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy MeasureTheory Metric
variable (D : Disk) (g : ℂ → ℝ)

def half : Disk := ⟨D.center,D.radius/2,half_pos D.pos⟩

theorem half_subset : (half D).region ⊆ D.region := closedBall_subset_closedBall (half_le_self D.pos.le)

theorem quarter : (half D).prob ≤ ENNReal.ofReal 4 • D.prob := by
  refine Disk.subprob (half_subset D) (by norm_num) (le_of_eq ?_)
  unfold Disk.area half
  ring

def first := D.radius*(∫ x, g x ∂D.prob)
def second := D.radius^2*(∫ x, g x^2 ∂D.prob)
def quadratic (t : ℝ) := ∫ x, (t-D.radius*g x)^2 ∂D.prob

theorem second_le : second D g ≤ ∫ x in D.region, g x^2 := by
  have hi : 0 ≤ ∫ x in D.region, g x^2 := integral_nonneg fun x => sq_nonneg _
  have hr : D.radius^2 ≤ D.area := le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.two_le_pi])
  unfold second
  rw [D.integral_prob,← mul_assoc,← div_eq_mul_inv]
  exact mul_le_of_le_one_left hi ((div_le_one D.area_pos).mpr hr)

theorem moments (h : ContinuousOn g D.region) (t : ℝ) :
    quadratic D g t = t^2-2*t*first D g+second D g := by
  have he (x : ℂ) : (t-D.radius*g x)^2 = (t^2-(2*t*D.radius)*g x)+D.radius^2*g x^2 := by ring
  have ha : Integrable (fun x => t^2-(2*t*D.radius)*g x) D.prob :=
    (integrable_const _).sub ((D.integrable h).const_mul _)
  have hb : Integrable (fun x => D.radius^2*g x^2) D.prob := (D.integrable (h.pow 2)).const_mul _
  unfold quadratic first second
  simp_rw [he]
  rw [integral_add ha hb,integral_sub (integrable_const _) ((D.integrable h).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
  ring

/-- Nested disk averages have a telescoping energy deficit. -/
theorem deficit (h : ContinuousOn g D.region) (t : ℝ) :
    2*t*first D g - t*first (half D) g ≤ t^2 + second D g - second (half D) g := by
  let f := fun z => (t/2-(half D).radius*g z)^2
  have hi : Integrable f D.prob := D.integrable ((continuousOn_const.sub (continuousOn_const.mul h)).pow 2)
  have hq := integral_mono_measure (quarter D) (.of_forall fun z => sq_nonneg (t/2-(half D).radius*g z))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,← integral_const_mul] at hq
  have h₁ : quadratic (half D) g (t/2) ≤ quadratic D g t := by
    refine hq.trans_eq (integral_congr_ae (.of_forall fun z => ?_))
    change 4*(t/2-D.radius/2*g z)^2 = _
    ring
  rw [moments _ _ (h.mono (half_subset D)),moments _ _ h] at h₁
  linarith only [h₁,sq_nonneg (t/2)]

end
end ZilberPink.GramRadius
