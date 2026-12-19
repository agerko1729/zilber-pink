import ZilberPink.FaceGrowthTests
import ZilberPink.FaceGrowthNorm
import ZilberPink.FaceGrowthApproach
import ZilberPink.ComparableEndsStable

/-!
# Hodge tests for arbitrary heights with a common weight filtration

We adapt `ComparableEndsPencilTests` by freezing only the fastest
variables. Partial limiting flags satisfy the same rank test on
the common weight filtration.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Filter Matrix WeightEstimate HodgeMinors WeightDescent NormedSpace
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
    {D : Chains (generator N (index 1))} (hW : CommonWeights N D)
    {v : α → Vec r} {z : α → Vec k} {y : α → Vec d} {t : α → ℝ} {β : α → ℝ} {R K : ℝ}
    (hS : BoxApproach l z y t β R)

include h hn hW hS

theorem common_estimates (hw : w = 2*p) (hi : ∀ᶠ i in l, Integral (v i))
    (hs : ∀ᶠ i in l, v i ∈ step a (H (z i,y i)) p) (hq : ∀ᶠ i in l, (pairing Q (v i) (v i)).re ≤ K) :
    ∃ (C : ℝ) (n : ℕ), ∀ᶠ i in l, v i ∈ D.level 0 ∧ ‖D.keep (-1) (v i)‖ ≤ C ∧ ‖v i‖ ≤ C * (t i)^n := by
  obtain ⟨T,C,hT,hC,hc⟩ := h.common_norm hn hW R
  obtain ⟨b,B,n,hB,hb⟩ := D.estimates (hn.rational_ray 1) (C*K) 1
  refine ⟨B*2^n,n,?_⟩
  have hy : ∀ᶠ i in l, ‖y i‖ ≤ 1/2 := hS.transverse.eventually (by
    filter_upwards [Metric.ball_mem_nhds (0:Vec d) (by norm_num : (0:ℝ)<1/2)] with x hx
    exact (mem_ball_zero_iff.mp hx).le)
  filter_upwards [hS.inside,hS.low.eventually (eventually_ge_atTop T),hS.large.eventually (eventually_gt_atTop (max 1 b)),hi,hs,hq,hy] with i hI hb' ht hi hs hq hy
  have hZ := hI.enlarge hb' le_rfl
  have hR : (z i,y i) ∈ region k d := ⟨fun j => (zero_lt_one.trans hT).trans_le (hZ.low j),mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))⟩
  obtain ⟨ht,hb'⟩ := max_lt_iff.mp ht
  have hp := zero_lt_one.trans ht
  have hq' := (hc _ _ _ hZ hy _ hi.real).1
  rw [sq_middle (h.marked _ hR).1 hw hi.real hs] at hq'
  let x := (t i:ℂ)*Complex.I
  have hx : x.im = t i := by simp [x]
  have hx' : ‖x‖ = t i := by simp [x,abs_of_pos hp]
  have hv := hb x (hx.symm ▸ hb') _ hi (hx.symm ▸ hq'.trans (mul_le_mul_of_nonneg_left hq hC.le))
  rw [one_smul,hx'] at hv
  refine ⟨hv.1,hv.2.1.trans (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num))),hv.2.2.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _) hB

include hF in
theorem common_tests [l.NeBot] {C : ℝ} {n : ℕ}
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ C * (t i)^n) (hs : ∀ᶠ i in l, v i ∈ step a (H (z i,y i)) p) :
    D.Tests l a (F 0) p (fun i => (action N (-z i)).mulVec (v i)) := by
  let U := fun i => (action N (-z i)).mulVec (v i)
  let T := fun i => (down (z i),y i)
  let S := fun i => (lowerPoint (z i) (t i),y i)
  have ht : Tendsto T l (𝓝 0) := hS.down_zero.prodMk_nhds hS.transverse
  have hu : Tendsto S l (𝓝 0) := hS.lower_zero.prodMk_nhds hS.transverse
  let G := projectStep a p ∘ F
  have hg : AnalyticAt ℂ G 0 := (analytic_projectStep a p hF.det).comp hF.analytic
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  have he : ∀ᶠ i in l, G (T i) (U i) = U i := by
    filter_upwards [ht.eventually hF.branches,ht.eventually hd,hs] with i hh hd hs
    apply SplitAnalytic.projector_fixes _ _ hd
    rw [← hh (z i) rfl p,step,columnSpace_mul] at hs
    obtain ⟨u,hu,he⟩ := hs
    unfold U
    rw [← he,mulVec_mulVec,← action_add hn.commute,neg_add_cancel,action_zero,one_mulVec]
    exact hu
  obtain ⟨M,W,hopen,hM⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  have hb := (h.grading hn hF (fun _ => zero_lt_one) D).lim.balancedSteps D
  have hc : ∀ᶠ i in l, D.BalancedSteps w a (F (S i)) := by
    filter_upwards [hu.eventually (h.face_balance hn hF hW),hS.inside,hS.low.eventually (eventually_gt_atTop 0)] with i hf hi hp
    exact hf _ hi.fastest_nonempty (z i) (fun j => hp.trans_le (hi.low j)) rfl
  apply Chains.BalancedSteps.tests D hb (hF.analytic.continuousAt.tendsto.comp hu)
    hc (b := fun i => G (S i) (U i)) (Eventually.of_forall fun _ => FixedPart.projection_mem ..)
  have hh := (hS.action_small hn hv).const_mul (M:ℝ)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [he,ht.eventually hopen,hu.eventually hopen] with i he ht hu
  have hg : ‖G (T i) - G (S i)‖ ≤ M * ‖down (z i)-lowerPoint (z i) (t i)‖ := by simpa [T,S] using hM.norm_sub_le ht hu
  have hl := ((G (T i) - G (S i)).le_opNorm (U i)).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,he,mul_assoc] at hl
  exact hl

end ZilberPink.Coordinates.JointCusp.Pencils
