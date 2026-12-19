import ZilberPink.MixedCuspFace
import ZilberPink.FaceGrowthPartial

/-!
# Integral rays in arbitrary translated faces

This extends the constructions in `FaceGrowthPencil`
and `FaceGrowthPartial` to independently weighted variables.
-/

namespace ZilberPink.Coordinates.JointCusp

open HodgeMinors WeightEstimate Matrix NormedSpace Set Filter HalfplaneProduct
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

theorem down_plus (x y : Vec k) : down (x+y) = down x * down y := by
  funext i
  simp [down,mul_add,Complex.exp_add]

theorem Pencils.weighted_shift (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N)
    (I : Finset (Fin k)) (m : Fin k → ℕ) (hm : ∀ i, i ∈ I ↔ 0 < m i) (z : Vec k)
    (hz : ∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im) {y : Vec d} (hy : y ∈ Metric.ball 0 1) :
    Shift w a Q (fun t => H (z + t • index m,y)) (exp (generator N (index m))) := by
  let f := fun t : ℂ => (z + t • index m,y)
  have hf (t : ℂ) : AnalyticAt ℂ f t := (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).prod analyticAt_const
  have hh (t : ℂ) (ht : 0 < t.im) : z + t • index m ∈ upper k := by
    intro i
    change 0 < (z i + t*(m i:ℂ)).im
    by_cases hi : i ∈ I
    · rw [Complex.add_im,mul_comm]
      exact add_pos_of_nonneg_of_pos (by simpa [hi] using hz i) (WallPlot.im_pos ((hm i).mp hi) ht)
    simpa [hi,Nat.eq_zero_of_not_pos (mt (hm i).mpr hi)] using hz i
  refine ⟨fun t ht => (h.marked (f t) ⟨hh _ ht,hy⟩).curve (hf _),?_,?_,h.isometry_ray hn m⟩
  · intro t ht
    have he : down (z + (t+1) • index m) = down (z + t • index m) := by
      rw [down_plus,down_plus,down_ray,down_ray,mul_add,mul_one,Complex.exp_add,turn,Complex.exp_two_pi_mul_I,mul_one]
    have ha := (h.agree hn (hh (t+1) (by simpa using ht)) (hh t ht) hy he).1
    have hb := congrArg (action N (z + (t+1) • index m) * ·) ha
    simp only [← mul_assoc,← action_add hn.commute,add_neg_cancel,action_zero,one_mul] at hb
    rw [show z + (t+1) • index m + -(z + t • index m) = index m by rw [add_smul,one_smul];abel] at hb
    exact hb
  have hr : (generator N (index m)).map (starRingEnd ℂ) = generator N (index m) := hn.rational_ray _ (starRingAut (R := ℂ))
  simpa only [expFlow,Complex.ofReal_one,one_smul] using expFlow_real hr 1

namespace Pencils

variable (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
include h hn hF

theorem face_limit_weighted :
    ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ I : Finset (Fin k), ∀ m : Fin k → ℕ, (∀ i, i ∈ I ↔ 0 < m i) →
      ∀ z : Vec k, (∀ i, if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im) → freeze I (down z) = x.1 →
      ∀ E : Chains (generator N (index m)), E.LimitFiltration w a (action N z * F x) := by
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  have hy : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), x.2 ∈ Metric.ball 0 1 :=
    continuousAt_snd.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hy,hF.analytic.eventually_analyticAt,hd,hF.branches.eventually_nhds] with x hy ha hd hb I m hm z hz he E
  let g := fun t : ℂ => (fun i => down z i * t ^ m i,x.2)
  have hg : AnalyticAt ℂ g 0 := (analyticAt_pi_iff.mpr fun i => analyticAt_const.fun_mul (analyticAt_id.pow (m i))).prod analyticAt_const
  have hg' : g 0 = x := by
    refine Prod.ext ?_ rfl
    rw [← he]
    funext i
    by_cases hi : i ∈ I
    · simp [g,freeze,hi,((hm i).mp hi).ne']
    simp [g,freeze,hi,Nat.eq_zero_of_not_pos (mt (hm i).mpr hi)]
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 x) := by simpa only [hg'] using hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let A := fun t => action N z * F (g t)
  have hA : AnalyticAt ℂ A 0 := analytic_matrix_mul analyticAt_const (ha.comp_of_eq hg hg')
  have he' : A 0 = action N z * F x := by simp only [A,hg']
  have hd' : (A 0).det ≠ 0 := by rw [he',det_mul]; exact mul_ne_zero (action_det hn.commute _) hd
  rw [← he']
  refine (h.weighted_shift hn I m hm z hz hy).limitFiltration E (nilpotent_generator hn.commute hn.nilp _) (hn.rational_ray _) hA hd' ?_
  filter_upwards [ht.eventually hb] with t ht b hb p
  have hs : down (z + b • index m) = (g t).1 := by rw [down_plus,down_ray,hb];rfl
  have hh := ht _ hs p
  have hc : action N (z + b • index m) = phase (generator N (index m)) b * action N z := by
    rw [add_comm,action_add hn.commute,action_smul]
  rw [hc,mul_assoc] at hh
  exact hh

end Pencils
end
end ZilberPink.Coordinates.JointCusp
