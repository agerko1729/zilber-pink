import ZilberPink.JointCuspExtension
import ZilberPink.JointCuspRay

/-! # Graded opposition on positive integral rays at a crossing -/

namespace ZilberPink.Coordinates.JointCusp

open HodgeMinors WeightEstimate Matrix NormedSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)

include h hn hF

theorem Pencils.limitFiltration {m : Fin k → ℕ} (hm : ∀ i, 0 < m i)
    (D : Chains (generator N (index m))) :
    ∀ᶠ y in 𝓝 (0:Vec d), D.LimitFiltration w a (F (0,y)) := by
  have h₀ : Tendsto (fun y : Vec d => ((0:Vec k),y)) (𝓝 0) (𝓝 0) := continuousAt_const.prodMk continuousAt_id
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  filter_upwards [Metric.ball_mem_nhds (0:Vec d) zero_lt_one,h₀.eventually hF.analytic.eventually_analyticAt,
    h₀.eventually hd,h₀.eventually hF.branches.eventually_nhds] with y hy ha hd hb
  let g := fun t : ℂ => (fun i => t ^ m i,y)
  have hg : AnalyticAt ℂ g 0 := (analyticAt_pi_iff.mpr fun i => analyticAt_id.pow (m i)).prod analyticAt_const
  have he : g 0 = (0,y) := Prod.ext (funext fun i => zero_pow (hm i).ne') rfl
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 (0,y)) := by simpa only [he] using hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg₀ : (F ∘ g) 0 = F (0,y) := congrArg F he
  rw [← hg₀]
  refine (h.ray hn hm hy).limitFiltration D (nilpotent_generator hn.commute hn.nilp _) (hn.rational_ray m)
    (ha.comp_of_eq hg he) (hg₀.symm ▸ hd) ?_
  filter_upwards [ht.eventually hb] with t ht z hz j
  have hu : down (z • index m) = (g t).1 := by rw [down_ray,hz]
  have hs := ht _ hu j
  rw [action_smul] at hs
  exact hs

theorem Pencils.lowers : ∀ᶠ y in 𝓝 (0:Vec d), ∀ i j,
    MapsTo (N i).mulVec (step a (F (0,y)) j) (step a (F (0,y)) (j-1)) := by
  have hl (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) : ∀ᶠ y in 𝓝 (0:Vec d), ∀ j,
      MapsTo (generator N (index m)).mulVec (step a (F (0,y)) j) (step a (F (0,y)) (j-1)) := by
    obtain ⟨D⟩ := exists_chains (hn.rational_ray m) (nilpotent_generator hn.commute hn.nilp _)
    exact (h.limitFiltration hn hF hm D).mono fun _ hd => hd.lower
  refine eventually_all.mpr fun i => ?_
  let m : Fin k → ℕ := fun j => if j = i then 2 else 1
  have hm : ∀ j, 0 < m j := by intro j; unfold m; split <;> decide
  have he : generator N (index m) - generator N (index 1) = N i := by
    have h₀ : index m = index 1 + Pi.single i 1 := by
      funext j
      by_cases h : j = i <;> norm_num [index,m,h]
    rw [h₀]
    have ha (z t : Vec k) : generator N (z+t) = generator N z + generator N t := by
      simp only [generator,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [ha,add_sub_cancel_left,generator_single,one_smul]
  filter_upwards [hl m hm,hl 1 (fun _ => zero_lt_one)] with y hy hh j v hv
  rw [← he,sub_mulVec]
  exact (stepSpace a (F (0,y)) (j-1)).sub_mem (hy _ hv) (hh _ hv)

end ZilberPink.Coordinates.JointCusp
