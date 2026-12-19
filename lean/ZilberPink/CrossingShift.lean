import ZilberPink.DivisorGeometryCover
import ZilberPink.ACIHeight

/-!
# Uniform half-plane slices at a crossing
-/

namespace ZilberPink.Coordinates.PuncturedCube

open Set Filter Energy.Hermitian.EndCover
open scoped Topology

variable {d : ℕ} (t : logRegion d) (i : Fin d)

noncomputable def line (z : ℂ) : Vec d := Function.update t.val i (Complex.I * z)

noncomputable def liftLine (z : ℂ) : logRegion d := cut (line t i z)

theorem line_mem {z : ℂ} (hz : z ∈ upper) : line t i z ∈ logRegion d := by
  intro j
  by_cases he : j = i
  · subst j
    simpa [line,Complex.mul_re] using (show 0 < z.im from hz)
  simpa [line,he] using t.property j

theorem analyticAt_line (z : ℂ) : AnalyticAt ℂ (line t i) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases he : j = i
  · subst j
    simp only [line,Function.update_self]
    exact analyticAt_const.mul analyticAt_id
  simp only [line,Function.update_of_ne he]
  exact analyticAt_const

theorem continuousAt_liftLine {z : ℂ} (hz : z ∈ upper) : ContinuousAt (liftLine t i) z :=
  (continuousAt_cut (line_mem t i hz)).comp (analyticAt_line t i z).continuousAt

noncomputable def origin : ℂ := -Complex.I * t.val i

theorem origin_im : (origin t i).im = -(t.val i).re := by simp [origin,Complex.mul_im]

theorem liftLine_origin : liftLine t i (origin t i) = t := by
  have he : line t i (origin t i) = t.val := by
    simp [line,origin,← mul_assoc]
  exact Subtype.ext (by rw [liftLine,he,val_cut t.property])

noncomputable def stride : ℝ := -(2 * Real.pi)

theorem line_shift (m : ℕ) {z : ℂ} (hz : z ∈ upper) :
    liftLine t i z = shift (m • Pi.single i 1) (liftLine t i (z + ((m*stride : ℝ) : ℂ))) := by
  have hy := shift_upper hz (m*stride)
  apply Subtype.ext
  change (cut (line t i z)).val = (cut (line t i (z + ((m*stride : ℝ) : ℂ)))).val + delta (m • Pi.single i 1)
  rw [val_cut (line_mem t i hz),val_cut (line_mem t i hy)]
  ext j
  simp only [line,delta,Pi.add_apply,Pi.smul_apply]
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,Pi.single_eq_same,nsmul_eq_mul,mul_one,stride]
    push_cast
    ring
  simp [h]

theorem eventually_high {b : ℝ} :
    ∀ᶠ u in 𝓝 (0 : Vec d), ∀ t : logRegion d, exp t.val = u → b < (origin t i).im := by
  have h : ∀ᶠ u in 𝓝 (0 : Vec d), ‖u i‖ < Real.exp (-b) :=
    (continuous_apply i).continuousAt.norm.eventually_lt continuousAt_const
      (show ‖(0 : Vec d) i‖ < Real.exp (-b) by simpa using Real.exp_pos (-b))
  filter_upwards [h] with u hu t he
  rw [← he,exp,Complex.norm_exp,Real.exp_lt_exp] at hu
  rw [origin_im]
  linarith only [hu]

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {f : Vec d → X}

theorem Holomorphic.line (h : Holomorphic M f) {z : ℂ} (hz : z ∈ upper) :
    M.HolomorphicCurveAt (M.value ∘ h.expMap ∘ liftLine t i) z := by
  let a := exp ∘ PuncturedCube.line t i
  have ha : AnalyticAt ℂ a z :=
    analyticAt_pi_iff.mpr fun j => (analyticAt_pi_iff.mp (analyticAt_line t i z) j).cexp
  obtain ⟨j,hj,hg⟩ := h (a z) (exp_mem.mpr (line_mem t i hz))
  let q := fun y => a y - a z
  have hq : AnalyticAt ℂ q z := ha.sub analyticAt_const
  have ht : Tendsto q (𝓝 z) (𝓝 0) := by simpa only [q,sub_self] using hq.continuousAt.tendsto
  have he : M.HolomorphicCurveAt (f ∘ a) z := by
    refine ⟨j,?_,?_⟩
    · simpa only [q,add_sub_cancel,Function.comp_apply] using ht.eventually hj
    simpa only [q,add_sub_cancel,Function.comp_def] using hg.comp_of_eq hq (sub_self (a z))
  apply he.congr
  filter_upwards [isOpen_upper.eventually_mem hz] with y hy
  change f (a y) = f (exp (cut (PuncturedCube.line t i y)).val)
  rw [val_cut (line_mem t i hy)]
  rfl

end ZilberPink.Coordinates.PuncturedCube
