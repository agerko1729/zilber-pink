import ZilberPink.RiemannCoverDistribution
import Mathlib.Analysis.Complex.CauchyIntegral

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

namespace Distribution

variable [MeasurableSpace Ω] (T : Distribution A) {t s : ℂ}

def cauchy (f : Ω → ℂ) (t : ℂ) : ℂ := T.val (divide A f t)

theorem cauchy_sub (h : Away A f t) (h' : Away A f s) :
    T.cauchy f s - T.cauchy f t = (s-t) * T.cauchy (divide A f t) s := by
  have he : divide A f s - divide A f t = (s-t) • divide A (divide A f t) s := by
    funext y
    change f y / (A.proj y-s) - f y / (A.proj y-t) = (s-t) * (f y / (A.proj y-t) / (A.proj y-s))
    by_cases hs : A.proj y = s
    · simp [h'.zero hs]
    by_cases ht : A.proj y = t
    · simp [h.zero ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht]
    ring
  unfold cauchy
  rw [← map_sub,he,map_smul,smul_eq_mul]

theorem cauchy_bounded (hf : f ∈ tests A) (h : Away A f t) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝 t, ‖T.cauchy f s‖ ≤ M := by
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.near hf.2)
  have hk : IsCompact (tsupport f) := hf.2
  have hc : ContinuousOn (fun z : Ω × ℂ => divide A f z.2 z.1) (tsupport f ×ˢ Metric.closedBall t r) := by
    refine (hf.1.continuous.comp continuous_fst).continuousOn.div
      ((A.cont.comp continuous_fst).sub continuous_snd).continuousOn ?_
    exact fun z hz => sub_ne_zero.mpr fun he => ht hz.2 ⟨_,hz.1,he⟩
  obtain ⟨M,hM⟩ := (hk.prod (isCompact_closedBall t r)).exists_bound_of_continuousOn hc
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn A.cont.continuousOn
  refine ⟨T.constant * (max 1 R)^2 * (1 + A.area.real (tsupport f)) * max 0 M,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hr] with s hs
  exact T.bound ((ht hs).test hf) hk (subset_closure.trans (support_divide A f s))
    (le_max_left _ _) (le_max_left _ _) (fun y hy => (hM (y,s) ⟨hy,hs⟩).trans (le_max_right _ _))
    (fun y hy => (hR y hy).trans (le_max_right _ _))

theorem cauchy_continuous (hf : f ∈ tests A) (h : Away A f t) : ContinuousAt (T.cauchy f) t := by
  obtain ⟨M,hM⟩ := T.cauchy_bounded (h.test hf) (h.mono (support_divide A f t))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl : ∀ᶠ s in 𝓝 t, ‖s-t‖ * M < ε :=
    ((continuous_id.sub continuous_const).norm.mul_const M).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [h.near hf.2,hM,hl] with s hs hm he
  rw [dist_eq_norm,T.cauchy_sub h hs,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) he

theorem analytic_cauchy (hf : f ∈ tests A) (h : Away A f t) : AnalyticAt ℂ (T.cauchy f) t := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [h.near hf.2] with s hs
  have he : HasDerivAt (T.cauchy f) (T.cauchy (divide A f s) s) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((T.cauchy_continuous (hs.test hf) (hs.mono (support_divide A f s))).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hs.near hf.2)] with y hy hy'
    rw [slope_def_field,T.cauchy_sub hs hy']
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hy)).symm
  exact he.differentiableAt

variable [T2Space Ω]

def value (x : Ω) : ℂ := T.val (kernel A (exists_selector A x).choose x)

theorem value_eq {x : Ω} (hf : Selector A f x) : T.value x = T.val (kernel A f x) := by
  obtain ⟨g,hg,he⟩ := (exists_selector A x).choose_spec.self_of_nhds.kernel_sub hf
  unfold value
  rw [← sub_eq_zero,← map_sub,he,T.zero g hg]

theorem analytic (x : Ω) : AnalyticAt ℂ (T.value ∘ (A.chart x).lift) (A.proj x) := by
  obtain ⟨f,hf⟩ := exists_selector A x
  have h := hf.self_of_nhds
  refine (T.analytic_cauchy (test_W plus h.test) h.away).congr ?_
  have ht : Tendsto (A.chart x).lift (𝓝 (A.proj x)) (𝓝 x) := by
    simpa only [(A.chart x).recover (A.mem x)] using (A.chart x).cont.tendsto (A.proj x)
  filter_upwards [ht.eventually hf,proj_germ A x] with z hz he
  change A.proj ((A.chart x).lift z) = z at he
  rw [comp_apply,T.value_eq hz,kernel,he]
  rfl

end Distribution

end
end ZilberPink.RiemannCover
