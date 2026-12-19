import ZilberPink.ComparableEndsTests
import ZilberPink.ComparableEndsGrading
import ZilberPink.ComparableEndsApproach

/-! # Verifying the limiting tests using the untwisted analytic frame -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Filter Matrix WeightEstimate HodgeMinors WeightDescent NormedSpace
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (D : Chains (generator N (index m)))
    {v : α → Vec r} {z : α → Vec k} {y : α → Vec d} {t : α → ℝ} {A R K : ℝ}
    (hS : Approach l z y t A R)

include h hn hm hS

theorem class_estimates (hw : w = 2*p) (hi : ∀ᶠ i in l, Integral (v i))
    (hs : ∀ᶠ i in l, v i ∈ step a (H (z i,y i)) p) (hq : ∀ᶠ i in l, (pairing Q (v i) (v i)).re ≤ K) :
    ∃ (C : ℝ) (n : ℕ), ∀ᶠ i in l, v i ∈ D.level 0 ∧ ‖D.keep (-1) (v i)‖ ≤ C ∧ ‖v i‖ ≤ C * (t i)^n := by
  obtain ⟨C,hC,hc⟩ := h.sector_norm hn hm D A
  obtain ⟨b,B,n,hB,hb⟩ := D.estimates (hn.rational_ray m) (C*K) 1
  refine ⟨B*2^n,n,?_⟩
  filter_upwards [hS.inside,hS.large.eventually hc,hS.large.eventually (eventually_gt_atTop (max 1 b)),hi,hs,hq] with i hI hc ht hi hs hq
  obtain ⟨ht,hb'⟩ := max_lt_iff.mp ht
  have hp := zero_lt_one.trans ht
  have hq' := (hc _ hI _ hi.real).1
  rw [sq_middle (h.marked _ (sector_mem hp hI)).1 hw hi.real hs] at hq'
  let x := (t i:ℂ)*Complex.I
  have hx : x.im = t i := by simp [x]
  have hx' : ‖x‖ = t i := by simp [x,abs_of_pos hp]
  have hv := hb x (hx.symm ▸ hb') _ hi (hx.symm ▸ hq'.trans (mul_le_mul_of_nonneg_left hq hC.le))
  rw [one_smul,hx'] at hv
  refine ⟨hv.1,hv.2.1.trans (le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num))),hv.2.2.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [ht]) _) hB

include hF in
theorem limiting_tests [l.NeBot] {C : ℝ} {n : ℕ}
    (hv : ∀ᶠ i in l, ‖v i‖ ≤ C * (t i)^n) (hs : ∀ᶠ i in l, v i ∈ step a (H (z i,y i)) p) :
    D.Tests l a (F 0) p (fun i => (action N (-z i)).mulVec (v i)) := by
  let U := fun i => (action N (-z i)).mulVec (v i)
  let T := fun i => (down (z i),y i)
  let S := fun i => ((0:Vec k),y i)
  have ht : Tendsto T l (𝓝 0) := hS.down_zero.prodMk_nhds hS.transverse
  have hu : Tendsto S l (𝓝 0) := tendsto_const_nhds.prodMk_nhds hS.transverse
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
  obtain ⟨M,W,hW,hM⟩ := hg.hasStrictFDerivAt.exists_lipschitzOnWith
  have hb := h.limitFiltration hn hF hm D
  apply Chains.LimitFiltration.tests D hb.self_of_nhds (hF.analytic.continuousAt.tendsto.comp hu)
    (hS.transverse.eventually hb) (b := fun i => G (S i) (U i)) (Eventually.of_forall fun _ => FixedPart.projection_mem ..)
  have hh := (hS.action_small hn hv).const_mul (M:ℝ)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [he,ht.eventually hW,hu.eventually hW] with i he ht hu
  have hg : ‖G (T i) - G (S i)‖ ≤ M * ‖down (z i)‖ := by simpa [T,S] using hM.norm_sub_le ht hu
  have hl := ((G (T i) - G (S i)).le_opNorm (U i)).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,he,mul_assoc] at hl
  exact hl

end ZilberPink.Coordinates.JointCusp.Pencils
