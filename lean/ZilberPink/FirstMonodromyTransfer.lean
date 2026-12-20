import ZilberPink.FirstMonodromyBranches
import ZilberPink.FirstMonodromyFamily

/-! A common fundamental matrix compares all nearby parameters on a
fixed subinterval of the path. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Set Matrix Metric
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {D : Set ℂ} {x y : D} {γ : Path x y} {A : Z × ℂ → Mat r} {a : Z}
    {W : I → Z → Mat r}

private theorem interval_ball (s : I) (ε : ℝ) : IsPreconnected (ball s ε) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : I → ℝ) '' ball s ε = Icc (0:ℝ) 1 ∩ ball (s:ℝ) ε := by
    ext u
    exact ⟨fun ⟨z,hz,he⟩ => he ▸ ⟨z.property,hz⟩,fun h => ⟨⟨u,h.1⟩,h.2,rfl⟩⟩
  rw [he]
  exact ((convex_Icc _ _).inter (convex_ball _ _)).isPreconnected

theorem Branches.transfer (h : Branches A a γ W) (s : I) (ha : AnalyticAt ℂ A (a,(γ s).val)) :
    ∃ U : Z × ℂ → Mat r, AnalyticAt ℂ U (a,(γ s).val) ∧
      (∀ᶠ p in 𝓝 (a,(γ s).val), Fundamental (fun t => A (p.1,t)) (fun t => U (p.1,t)) p.2) ∧
      ∀ᶠ t in 𝓝 s, W t =ᶠ[𝓝 a] fun w => U (w,(γ t).val) * W s w := by
  obtain ⟨U,hu,h₀,hU⟩ := exists_family_fundamental ha
  refine ⟨U,hu,hU,?_⟩
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp (eventually_eventually_nhds.mpr hU)
  obtain ⟨ε,hε,hJ⟩ := Metric.mem_nhds_iff.mp ((continuous_subtype_val.comp γ.continuous).continuousAt.eventually hT)
  filter_upwards [ball_mem_nhds s hε] with t ht
  filter_upwards [h,h₀,hS] with w hw hw₀ hwS
  have hk (v : I) (hv : v ∈ ball s ε) : ∀ᶠ z in 𝓝 (γ v).val,
      Fundamental (fun t => A (w,t)) (fun t => U (w,t)) z := by
    have hj := hST (show (w,(γ v).val) ∈ S ×ˢ T from ⟨hwS,hJ hv⟩)
    exact (continuousAt_const.prodMk continuousAt_id).eventually hj
  have he := hw.constant_in_frame (interval_ball s ε) hk (mem_ball_self hε) ht
  change (U (w,(γ s).val))⁻¹ * W s w = (U (w,(γ t).val))⁻¹ * W t w at he
  rw [hw₀,inv_one,one_mul] at he
  rw [he,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hk t ht).self_of_nhds.1)]

theorem analytic_inv_family {L : Z → Mat r} (h : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) :
    AnalyticAt ℂ (fun w => (L w)⁻¹) a := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hg : AnalyticAt ℂ (Ring.inverse : Mat r → Mat r) (L a) := analyticAt_inverse (𝕜:=ℂ) hu.unit
  simpa only [Matrix.nonsing_inv_eq_ringInverse,Function.comp_def] using hg.comp h

theorem Branches.analytic (h : Branches A a γ W) (ha : ∀ s, AnalyticAt ℂ A (a,(γ s).val))
    (h₀ : AnalyticAt ℂ (W 0) a) (s : I) : AnalyticAt ℂ (W s) a := by
  let E := fun s => AnalyticAt ℂ (W s) a
  have he : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun t => by
    obtain ⟨U,hu,hU,hh⟩ := h.transfer t (ha t)
    have hg : Continuous (fun u : I => (a,(γ u).val)) := continuous_const.prodMk (continuous_subtype_val.comp γ.continuous)
    filter_upwards [hh,hg.continuousAt.eventually (hu.eventually_analyticAt.and hU)] with v hv hk
    apply propext
    let K := fun w => U (w,(γ v).val)
    have hf : AnalyticAt ℂ K a := hk.1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hd : (K a).det ≠ 0 := hk.2.1
    have hc : ContinuousAt (fun w => (K w).det) a := continuous_id.matrix_det.continuousAt.comp hf.continuousAt
    constructor
    · intro hw
      apply ((analytic_inv_family hf hd).fun_mul hw).congr
      filter_upwards [hv,hc.eventually_ne hd] with w hw' hn
      change (K w)⁻¹ * W v w = W t w
      rw [hw']
      exact nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)
    exact fun hw => (hf.fun_mul hw).congr hv.symm
  change E s
  rw [he.apply_eq_of_preconnectedSpace s 0]
  exact h₀

end
end ZilberPink.Fuchsian.Infinitesimal
