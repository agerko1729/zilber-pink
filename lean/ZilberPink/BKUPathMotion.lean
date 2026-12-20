import ZilberPink.BKUPathBridge
import ZilberPink.PointMotionMark

/-!
# Controlling the marked metric along a punctured line

The path to the reference point is constructed using
holomorphic disks. A single path works for every diagonal entry.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Metric PunctureChain
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- In the reference marking at z there is a path from x whose
transported Weil form has all diagonal entries at most T. -/
def MetricPath (z x : X) (T : ℝ) : Prop :=
  ∃ γ : Path (M.point x) (M.point z),
    ∀ i, (weilForm V.weight V.label (V.Q z) (V.transportedFrame γ).val i i).re ≤ T

omit [IrreducibleSpace X] in
theorem MetricPath.mono {V : Variation M r} {z x : X} {T U : ℝ} (h : V.MetricPath z x T) (hu : T ≤ U) :
    V.MetricPath z x U := h.imp fun _ h i => (h i).trans hu

private def carries (z x y : X) (C : ℝ) : Prop :=
  ∀ T, 0 ≤ T → V.MetricPath z x T → V.MetricPath z y (C*T)

private def pathCost (z : X) (f : ℂ → X) : Cost ℂ where
  move x y C := 0 ≤ C ∧ V.carries z (f x) (f y) C ∧ V.carries z (f y) (f x) C
  mono h hC := ⟨h.1.trans hC,fun T ht hx => (h.2.1 T ht hx).mono (mul_le_mul_of_nonneg_right hC ht),
    fun T ht hy => (h.2.2 T ht hy).mono (mul_le_mul_of_nonneg_right hC ht)⟩
  symm h := ⟨h.1,h.2.2,h.2.1⟩
  trans h g := ⟨mul_nonneg h.1 g.1,fun T ht hx => by
    rw [mul_assoc,mul_left_comm]
    exact g.2.1 _ (mul_nonneg h.1 ht) (h.2.1 T ht hx),fun T ht hy => by
    rw [mul_assoc]
    exact h.2.2 _ (mul_nonneg g.1 ht) (g.2.2 T ht hy)⟩

private theorem exists_pathCost (hs : M.Smooth) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ (z : X) (P : Finset ℂ) (f : ℂ → X),
      (∀ t ∉ P, M.HolomorphicCurveAt f t) → (V.pathCost z f).Disks P s := by
  obtain ⟨s,hs₀,hs₁,h⟩ := DiskMetric.exists_diagonal_disk V.weight V.label
  have hd (z : X) (g : ℂ → X) (hg : ∀ t ∈ ball 0 1, M.HolomorphicCurveAt g t) (t : ℂ) (ht : ‖t‖ ≤ s) :
      V.carries z (g 0) (g t) 2 := by
    rintro T hT ⟨γ,hγ⟩
    obtain ⟨δ,H,h₀,h₁,hH⟩ := V.exists_marked_motion hs hg γ (mem_ball_zero_iff.mpr (by linarith : ‖t‖ < 1)) rfl rfl
    refine ⟨δ,fun i => ?_⟩
    have hh := h _ H hH t ht i
    rw [h₀,h₁] at hh
    linarith [hγ i]
  refine ⟨s/2,by positivity,by linarith,fun z P f hf g hg t ht => ?_⟩
  have hh (u : ℂ) (hu : u ∈ ball 0 1) : M.HolomorphicCurveAt (f ∘ g) u :=
    (hf _ (hg u hu).2).comp (hg u hu).1
  refine ⟨by norm_num,hd z (f ∘ g) hh t (by linarith),?_⟩
  let j := fun u : ℂ => t + u / 2
  have hj (u : ℂ) (hu : u ∈ ball 0 1) : M.HolomorphicCurveAt ((f ∘ g) ∘ j) u := by
    have hc : j u ∈ ball 0 1 := mem_ball_zero_iff.mpr (by
      apply (norm_add_le _ _).trans_lt
      rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
      linarith [mem_ball_zero_iff.mp hu])
    exact (hh (j u) hc).comp (analyticAt_const.add analyticAt_id.div_const)
  have ht' : ‖-2*t‖ ≤ s := by rw [norm_mul,show ‖(-2:ℂ)‖ = 2 by norm_num]; linarith
  simpa only [Function.comp_apply,show j 0 = t by simp [j],show j (-2*t) = 0 by unfold j;ring]
    using hd z ((f ∘ g) ∘ j) hj _ ht'

/-- Uniform in the holomorphic curve and configuration of deleted parameters. -/
theorem metricPath_punctures (hs : M.Smooth) (n : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (P : Finset ℂ) (R : ℝ), P.card ≤ n → 0 ≤ R →
      (∀ t ∈ P, ∀ b : Bool, Real.exp (-R) ≤ ‖t-endpoint b‖) →
      ∀ (f : ℂ → X), (∀ t ∉ P, M.HolomorphicCurveAt f t) → ∀ (z : X) (T : ℝ), 0 ≤ T →
        V.MetricPath z (f 0) T → V.MetricPath z (f 1) (C*(1+R)^N*T) := by
  obtain ⟨s,hs₀,hs₁,h⟩ := V.exists_pathCost hs
  obtain ⟨C,N,hC,hN⟩ := exists_cost n hs₀ hs₁
  exact ⟨C,N,hC,fun P R hn hr hp f hf z =>
    (hN P R hn hr hp (V.pathCost z f) (h z P f hf)).2.1⟩

end
end ZilberPink.Coordinates.Variation
