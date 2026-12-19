import ZilberPink.FaceGrowthPencil
import ZilberPink.FaceGrowthChange

/-!
# The limiting filtration along a translated face

Allow the other punctured coordinates to remain arbitrary.
After twisting by their fixed logarithms the resulting frame has
graded opposition for the sum over the selected face.
-/

namespace ZilberPink.Coordinates.JointCusp

open Filter Matrix WeightEstimate HalfplaneProduct HodgeMinors Set NormedSpace
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {D : Chains (generator N (index 1))}

def freeze (I : Finset (Fin k)) (x : Vec k) : Vec k := fun i => if i ∈ I then 0 else x i

theorem norm_freeze (I : Finset (Fin k)) (x : Vec k) : ‖freeze I x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  unfold freeze
  split
  · simp
  exact norm_le_pi_norm _ _

namespace Pencils

variable (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : JointCusp.Unwinds a H N F)
include h hn hF

theorem face_limit :
    ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ I : Finset (Fin k), ∀ (z : Vec k), z ∈ upper k → freeze I (down z) = x.1 →
      ∀ E : Chains (face N I), E.LimitFiltration w a (action N z * F x) := by
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  have hy : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), x.2 ∈ Metric.ball 0 1 :=
    continuousAt_snd.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [hy,hF.analytic.eventually_analyticAt,hd,hF.branches.eventually_nhds] with x hy ha hd hb I z hz he E
  let g := fun t : ℂ => (fun i => if i ∈ I then down z i * t else down z i,x.2)
  have hg : AnalyticAt ℂ g 0 := by
    refine (analyticAt_pi_iff.mpr fun i => ?_).prod analyticAt_const
    by_cases hi : i ∈ I
    · simp only [hi,if_true]; exact analyticAt_const.fun_mul analyticAt_id
    simp only [hi,if_false]; exact analyticAt_const
  have hg' : g 0 = x := by
    refine Prod.ext ?_ ?_
    · rw [← he]
      simp only [g,mul_zero]
      rfl
    rfl
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 x) := by simpa only [hg'] using hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let A := fun t => action N z * F (g t)
  have hA : AnalyticAt ℂ A 0 := analytic_matrix_mul analyticAt_const (ha.comp_of_eq hg hg')
  have he' : A 0 = action N z * F x := by simp only [A,hg']
  have hd' : (A 0).det ≠ 0 := by rw [he',det_mul]; exact mul_ne_zero (action_det hn.commute _) hd
  have hz' (i) : if i ∈ I then 0 ≤ (z i).im else 0 < (z i).im := by split <;> first | exact (hz i).le | exact hz i
  rw [← he']
  refine (h.face_shift hn I z hz' hy).limitFiltration E (nilpotent_generator hn.commute hn.nilp _) (hn.rational_ray _) hA hd' ?_
  filter_upwards [ht.eventually hb] with t ht b hb p
  have hs : down (rayAt I z b) = (g t).1 := by rw [rayAt_down,hb]
  have hh := ht _ hs p
  have hc : action N (rayAt I z b) = phase (face N I) b * action N z := by
    rw [rayAt,add_comm,action_add hn.commute,action_smul]
    rfl
  rw [hc,mul_assoc] at hh
  exact hh

theorem face_balance (hc : CommonWeights N D) :
    ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ (I : Finset (Fin k)), I.Nonempty → ∀ z : Vec k, z ∈ upper k →
      freeze I (down z) = x.1 → D.BalancedSteps w a (F x) := by
  have hg := h.grading hn hF (fun _ => zero_lt_one) D
  filter_upwards [h.face_limit hn hF] with x hx I hi z hz he
  obtain ⟨E,hE⟩ := hc I hi
  refine D.balancedSteps_change E (fun j => (hE j).symm) (action_det hn.commute z) ?_ ((hx I z hz he E).balancedSteps E)
  intro j v hv
  have hd := hg.difference (hg.lower_weight z hv)
  simpa only [sub_add_cancel] using (D.level j).add_mem (D.level_mono (by omega) hd) hv

end Pencils
end
end ZilberPink.Coordinates.JointCusp
