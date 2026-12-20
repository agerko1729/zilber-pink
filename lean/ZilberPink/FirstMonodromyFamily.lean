import ZilberPink.FirstMonodromyRadial

/-! Holomorphic dependence of the normalized fundamental matrix on the
coefficient family and the space variable. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Metric Set
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {A : Z × ℂ → Mat r} {x : ℂ} {a : Z}

theorem exists_family_fundamental (ha : AnalyticAt ℂ A (a,x)) :
    ∃ U : Z × ℂ → Mat r, AnalyticAt ℂ U (a,x) ∧ (∀ᶠ w in 𝓝 a, U (w,x) = 1) ∧
      ∀ᶠ p in 𝓝 (a,x), Fundamental (fun t => A (p.1,t)) (fun t => U (p.1,t)) p.2 := by
  obtain ⟨U,hu,he⟩ := exists_radial ha
  let K := ‖A (a,x)‖+1
  have hK : 0 < K := by unfold K;positivity
  obtain ⟨D,hD,V,hV,h⟩ := mem_nhds_prod_iff.mp
    (ha.eventually_analyticAt.and ((ha.continuousAt.norm.eventually_lt_const (lt_add_one _)).and he))
  obtain ⟨R,hR,hv⟩ := Metric.mem_nhds_iff.mp hV
  let s := min R ((1/2)/K)
  have hs : 0 < s := lt_min hR (div_pos (by norm_num) hK)
  have hsmall : K*s < 1 := by
    rw [mul_comm]
    exact ((le_div_iff₀ hK).mp (min_le_right _ _)).trans_lt (by norm_num)
  have hv' : ball x s ⊆ V := (ball_subset_ball (min_le_left _ _)).trans hv
  have hj (w : Z) (hw : w ∈ D) : U (w,x) = 1 ∧ ∀ z ∈ ball x s,
      HasDerivAt (fun t => U (w,t)) (A (w,z) * U (w,z)) z := by
    let B := fun t => A (w,t)
    have hb (z : ℂ) (hz : z ∈ ball x s) := h (show (w,z) ∈ D ×ˢ V from ⟨hw,hv' hz⟩)
    have hd : DifferentiableOn ℂ B (ball x s) := fun z hz =>
      ((hb z hz).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
    obtain ⟨W,h₀,hW⟩ := exists_sum hd hs (fun z hz => (hb z hz).2.1.le) hsmall
    have hf (z : ℂ) (hz : z ∈ ball x s) : U (w,z) = W z := by
      apply (hb z hz).2.2 W h₀
      intro t
      apply hW
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)
    refine ⟨(hf x (mem_ball_self hs)).trans h₀,fun z hz => ?_⟩
    rw [hf z hz]
    exact (hW z hz).congr_of_eventuallyEq ((isOpen_ball.eventually_mem hz).mono hf)
  have hx := (hj a (mem_of_mem_nhds hD)).1
  have hc : ContinuousAt (fun p => (U p).det) (a,x) :=
    continuous_id.matrix_det.continuousAt.comp hu.continuousAt
  refine ⟨U,hu,Filter.mem_of_superset hD fun w hw => (hj w hw).1,?_⟩
  filter_upwards [hc.eventually_ne (by simp [hx] : (U (a,x)).det ≠ 0),continuousAt_fst.eventually hD,
    continuousAt_snd.eventually (ball_mem_nhds x hs)] with p hp h₁ h₂
  exact ⟨hp,(hj p.1 h₁).2 p.2 h₂⟩

end
end ZilberPink.Fuchsian.Infinitesimal
