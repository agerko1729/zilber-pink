import ZilberPink.DirichletWeightedConvolution
import ZilberPink.DirichletCriterionFamily

/-!
# Reciprocal sign from linear distributional inequalities
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {U : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

theorem Distribution.local_laplacian (h : Distribution U f)
    (he : LocallyLipschitzOn U f) (hm : Measurable f) (hp : ∀ z ∈ U, 0 < f z) (hz : U ∈ 𝓝 z) :
    ∃ V, z ∈ V ∧ IsOpen V ∧ ∃ m, Weak.Laplacian V (Weak.reciprocal ∘ f) m := by
  classical
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hz
  let r := s/3
  have hr : 0 < r := by unfold r; positivity
  let V := ball z r
  let K := closedBall z (2*r)
  have hK : K ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans hsub
  have hV : V ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let q := K.indicator f
  have hq : Integrable q := ((he.continuousOn.mono hK).integrableOn_compact
    (isCompact_closedBall _ _)).integrable_indicator isClosed_closedBall.measurableSet
  have hd := h.mono hK (g := q) (fun _ hy => (indicator_of_mem hy f).symm)
  have hq0 (x : ℂ) : 0 ≤ q x := by
    by_cases hx : x ∈ K
    · simpa only [q,indicator_of_mem hx] using (hp x (hK hx)).le
    simp only [q,indicator_of_notMem hx,le_refl]
  let a := fun n : ℕ => 1 / ((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hl : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ : ℕ → ContDiffBump (0:ℂ) := fun n =>
    ⟨r * a n / 2,r * a n,half_pos (mul_pos hr (ha n)),half_lt_self (mul_pos hr (ha n))⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by simpa only [φ,mul_zero] using hl.const_mul r
  let E := fun n x => Weak.mollify (φ n) q x + a n
  have hE (n : ℕ) : ContDiff ℝ ∞ (E n) := by
    have ha' : ContDiff ℝ ∞ (Weak.mollify (φ n) q) :=
      (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hq.locallyIntegrable
    exact ha'.add contDiff_const
  have hE0 (n : ℕ) (x : ℂ) : 0 < E n x := by
    refine add_pos_of_nonneg_of_pos ?_ (ha n)
    exact integral_nonneg fun y => mul_nonneg ((φ n).nonneg_normed y) (hq0 (x-y))
  have hv (n : ℕ) (x : ℂ) (hx : x ∈ V) :
      2 * (Weak.partialDeriv 1 (E n) x ^ 2 + Weak.partialDeriv Complex.I (E n) x ^ 2) ≤
        E n x * Weak.lap (E n) x := by
    refine variation_of_operator (hE0 n x) fun c => ?_
    have hh : closedBall x (φ n).rOut ⊆ K := by
      intro y hy
      have hy' : dist y x ≤ r*a n := hy
      have hx' : dist x z < r := hx
      have hc : a n ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n))
      exact (dist_triangle y x z).trans (by linarith [mul_le_mul_of_nonneg_left hc hr.le])
    rw [show E n = (fun y => Weak.mollify (φ n) q y + a n) from rfl,operator_shift]
    exact add_nonneg (hd.mollify_nonneg hq.locallyIntegrable _ hh c)
      (mul_nonneg (by positivity) (ha n).le)
  have ht (x : ℂ) (hx : x ∈ V) : Tendsto (fun n => E n x) atTop (𝓝 (f x)) := by
    have ht : Tendsto q (𝓝 x) (𝓝 (f x)) :=
      (he.continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hx) (hV.trans hK))).tendsto.congr'
        (mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hy => (indicator_of_mem (hV hy) f).symm)
    have hh : Tendsto (fun n => Weak.mollify (φ n) q x) atTop (𝓝 (f x)) :=
      ContDiffBump.convolution_tendsto_right hφ (.of_forall fun _ => hq.aestronglyMeasurable)
        (ht.comp tendsto_snd) tendsto_const_nhds
    simpa only [add_zero] using hh.add hl
  obtain ⟨m,hL,_⟩ := Weak.flux_of_variation_limit isOpen_ball (he.mono (hV.trans hK)) hm
    (fun x hx => hp _ (hK (hV hx))) (fun n => (hE n).continuous.measurable)
    (fun n x _ => hE0 n x) (fun n _ _ => ((hE n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hv ht
  exact ⟨V,mem_ball_self hr,isOpen_ball,m,hL⟩

end
end ZilberPink.Energy.Dirichlet.Weighted

namespace ZilberPink.Energy.Characters

open Function Set Filter MeasureTheory Dirichlet Dirichlet.Weighted
open scoped Topology

theorem sign_of_distribution {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    (hr : A.Regular e) (hp : ∀ x, 0 < e x)
    (hs : ∀ x, ∃ U ∈ 𝓝 (A.proj x), Distribution U (e ∘ (A.chart x).lift)) : ReciprocalSign A e := by
  intro i f hf hc ht hn
  refine sign_of_local_laplacian ?_ hf hc ht hn
  intro z hz
  let x := (A.chart i).lift z
  have hx : A.proj x = z := (A.chart i).proj z hz
  obtain ⟨U,hU,hS⟩ := hs x
  have hg := (A.chart x).agree (A.chart i) (A.mem x) ((A.chart i).mem hz)
  rw [hx] at hU hg
  obtain ⟨V,hv,ho,hz'⟩ := mem_nhds_iff.mp (inter_mem ((A.chart i).open_domain.mem_nhds hz) (inter_mem hU hg))
  have he : Distribution V (e ∘ (A.chart i).lift) :=
    hS.mono (fun _ h => (hv h).2.1) (fun _ h => congrArg e (hv h).2.2)
  exact he.local_laplacian ((hr i).mono (fun _ h => (hv h).1))
    (hr.continuous.comp (A.chart i).cont).measurable (fun y _ => hp _) (ho.mem_nhds hz')

end ZilberPink.Energy.Characters
