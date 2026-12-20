import ZilberPink.CauchyVectorBound

/-!
# Analyticity of the Cauchy transform of a bounded test functional
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

open WeightedPlane
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

variable {T : Functional A ι} {f : Test A ι} {x y : ℂ}

def transform (T : Functional A ι) (f : Test A ι) (x : ℂ) := T (divided f x)

omit [Fintype ι] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] in
theorem transform_sub (hx : Clear f x) (hy : Clear f y) :
    transform T f y - transform T f x = (y-x) * transform T (divided f x) y := by
  unfold transform
  rw [← map_sub,sub_divided hx hy,map_smul,smul_eq_mul]

theorem Bounded.bounded_near (hT : Bounded T) (hx : Clear f x) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 x, ‖transform T f t‖ ≤ M := by
  obtain ⟨n,c,hc,h⟩ := hT
  obtain ⟨M,hM⟩ := hx.estimate n
  exact ⟨c*M,hM.mono fun t ht => (h _).trans (mul_le_mul_of_nonneg_left ht hc)⟩

theorem Bounded.continuous (hT : Bounded T) (hx : Clear f x) : ContinuousAt (transform T f) x := by
  obtain ⟨M,hM⟩ := hT.bounded_near (hx.divided hx)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hl : ∀ᶠ s in 𝓝 x, ‖s-x‖ * M < ε :=
    ((continuous_id.sub continuous_const).norm.mul_const M).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hx.near,hM,hl] with s hs hm he
  rw [dist_eq_norm,transform_sub hx hs,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) he

theorem Bounded.analytic (hT : Bounded T) (hx : Clear f x) : AnalyticAt ℂ (transform T f) x := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hx.near] with t ht
  have h : HasDerivAt (transform T f) (transform T (divided f t) t) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hT.continuous (ht.divided ht)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ht.near] with s hs hs'
    rw [slope_def_field,transform_sub ht hs']
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)).symm
  exact h.differentiableAt

end CauchySystem
end
end ZilberPink.RiemannCover
