import ZilberPink.BranchTest
import ZilberPink.LocalInertiaTransport

/-! # Period values on all branches of a cusp in one reference marking -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Set Filter JointCusp BranchProbe PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d c r p : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Space k d → X} (P : V.PowerCusp f)
    {b : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup b ≤ Γ)
    (η : Path (M.point P.center) (M.point b))

def mark (z : Vec k) := (V.transportChange η).l * action P.N z

omit [IrreducibleSpace X] in
theorem mark_det (z : Vec k) : (P.mark η z).det ≠ 0 := by
  rw [mark,Matrix.det_mul]
  exact mul_ne_zero (V.transportChange η).det_left_ne_zero (action_det P.logs.commute z)

theorem at_reference : ∀ᶠ x in 𝓝 (0:Space k d), ∀ z, down z = x.1 →
    ∃ C : polarizedFrames V.weight V.label (V.Q b), C.val = P.mark η z * P.F x ∧
      PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point (f (raise P.m x))) ∧
      ∀ p, step V.label C.val p = (V.transportChange η).l.mulVec '' step V.label (P.H (z,x.2)) p := by
  have hd := P.unwinds.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne P.unwinds.det)
  filter_upwards [P.unwinds.branches,hd,Metric.ball_mem_nhds (0:Space k d) zero_lt_one] with x he hd hx z hz
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
  have ht : (z,x.2) ∈ region k d := by
    refine ⟨fun i => WeightEstimate.upper_of_exp ?_,mem_ball_zero_iff.mpr hy⟩
    change ‖down z i‖ < 1
    rw [hz]
    exact (norm_le_pi_norm _ _).trans_lt hx
  obtain ⟨γ,hγ⟩ := P.transport _ ht
  have hg : (V.transportedFrame (γ.trans η)).val = (V.transportChange η).l * P.H (z,x.2) := by
    rw [← hγ]
    change (V.transportChange (γ.trans η)).l * _ = (V.transportChange η).l * ((V.transportChange γ).l * _)
    rw [V.transportChange_trans_mul,RationalChange.mul_l,mul_assoc]
  let A := P.mark η z * P.F x
  have hA : A.det ≠ 0 := by rw [show A = P.mark η z * P.F x from rfl,Matrix.det_mul];exact mul_ne_zero (P.mark_det η z) hd
  have hh (p) : step V.label A p = step V.label (V.transportedFrame (γ.trans η)).val p := by
    unfold A mark
    rw [mul_assoc,hg]
    exact step_mul_congr _ (he z hz p)
  let C : polarizedFrames V.weight V.label (V.Q b) := ⟨A,hA,_,V.polarized_transportedFrame _,hh⟩
  let T : polarizedFrames V.weight V.label (V.Q b) := ⟨_,(V.polarized_transportedFrame (γ.trans η)).mem_polarizedFrames⟩
  have hu : PolarizedQuotient.mk Γ C = PolarizedQuotient.mk Γ T := (mk_eq_iff Γ _ _).mpr ⟨1,Γ.one_mem,fun p => (hh p).symm.trans (one_step_image _ _ _).symm⟩
  refine ⟨C,rfl,?_,fun p => ?_⟩
  · simpa only [hz,raise] using hu.trans (V.mk_transportedFrame (γ.trans η) hΓ)
  change step V.label A p = _
  rw [hh,hg]
  exact columnSpace_mul _ _ _

theorem around_reference : ∀ᶠ x in 𝓝 (0:Space k d), ∀ z, down z = x.1 →
    ∀ᶠ t in 𝓝 (0:Parameters k d), ∃ C : polarizedFrames V.weight V.label (V.Q b),
      C.val = P.mark η z * frame P.N P.F x t ∧ PolarizedQuotient.mk Γ C = V.polarizedPeriodMap hΓ (M.point (f (raise P.m (move x t)))) := by
  filter_upwards [(P.at_reference hΓ η).eventually_nhds] with x hx z hz
  have h : AnalyticAt ℂ (move x) 0 := analytic_move analyticAt_const analyticAt_id
  have ht : Tendsto (move x) (𝓝 0) (𝓝 x) := by simpa only [move_zero] using h.continuousAt.tendsto
  filter_upwards [ht.eventually hx] with t hv
  obtain ⟨C,hC,hm,_⟩ := hv (z+(split k d t).1) (by rw [move_eq x hz])
  refine ⟨C,?_,hm⟩
  simp only [hC,mark,frame,action_add P.logs.commute,mul_assoc]

end
end ZilberPink.Coordinates.Variation.PowerCusp
