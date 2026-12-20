import ZilberPink.FirstMonodromyTransfer

/-! Analyticity in the parameters at one fixed point propagates
throughout a connected region for a single-valued horizontal comparison. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set Metric Fuchsian.DiskFlow Fuchsian.Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E}
  {A B G : ℂ × E → Mat r} {x : ℂ}

private theorem family_frame (ha : AnalyticAt ℂ A (x,s)) :
    ∃ U : ℂ × E → Mat r, ∀ᶠ p in 𝓝 (x,s), AnalyticAt ℂ U p ∧
      Fundamental (fun t => A (t,p.2)) (fun t => U (t,p.2)) p.1 := by
  have hs : AnalyticAt ℂ (fun p : E × ℂ => (p.2,p.1)) (s,x) := analyticAt_snd.prod analyticAt_fst
  obtain ⟨U,hu,_,hU⟩ := exists_family_fundamental (ha.comp_of_eq hs rfl)
  have ht : AnalyticAt ℂ (fun p : ℂ × E => (p.2,p.1)) (x,s) := analyticAt_snd.prod analyticAt_fst
  exact ⟨_,(hu.comp_of_eq ht rfl).eventually_analyticAt.and (ht.continuousAt.eventually hU)⟩

private theorem analytic_transfer (ha : AnalyticAt ℂ A (x,s)) (hb : AnalyticAt ℂ B (x,s))
    (hg : ∀ᶠ p in 𝓝 (x,s), Between (fun t => A (t,p.2)) (fun t => B (t,p.2)) (fun t => G (t,p.2)) p.1) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ ball x R, AnalyticAt ℂ (fun y => G (z,y)) s →
      ∀ w ∈ ball x R, AnalyticAt ℂ G (w,s) := by
  obtain ⟨U,hU⟩ := family_frame ha
  obtain ⟨V,hV⟩ := family_frame hb
  obtain ⟨D,hD,T,hT,h⟩ := mem_nhds_prod_iff.mp (hU.and (hV.and hg))
  obtain ⟨R,hR,hd⟩ := Metric.mem_nhds_iff.mp hD
  have hk (z : ℂ) (hz : z ∈ ball x R) (y : E) (hy : y ∈ T) :=
    h (show (z,y) ∈ D ×ˢ T from ⟨hd hz,hy⟩)
  refine ⟨R,hR,fun z hz hG w hw => ?_⟩
  let L := fun p => (V p)⁻¹ * G p * U p
  have hL (y : E) (hy : y ∈ T) (v : ℂ) (hv : v ∈ ball x R) :
      HasDerivAt (fun t => L (t,y)) 0 v := by
    obtain ⟨hu,hv,hg⟩ := hk v hv y hy
    exact hu.2.constant hv.2 hg
  have he : (fun p => V p * L (z,p.2) * (U p)⁻¹) =ᶠ[𝓝 (w,s)] G := by
    filter_upwards [(continuous_fst.tendsto (w,s)).eventually (isOpen_ball.mem_nhds hw),
      (continuous_snd.tendsto (w,s)).eventually hT] with p hp ht
    have h' := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x R).isPreconnected
      (fun _ hu => (hL p.2 ht _ hu).differentiableAt.differentiableWithinAt)
      (fun _ hu => (hL p.2 ht _ hu).deriv) hz hp
    change L (z,p.2) = L p at h'
    have hh := hk p.1 hp p.2 ht
    rw [h']
    simp only [L,mul_assoc,(U p).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hh.1.2.1),mul_one,
      (V p).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hh.2.1.2.1)]
  have hz' := hk z hz s (mem_of_mem_nhds hT)
  have hw' := hk w hw s (mem_of_mem_nhds hT)
  have hf : AnalyticAt ℂ (fun t : E => (z,t)) s := analyticAt_const.prod analyticAt_id
  have hM : AnalyticAt ℂ (fun y => L (z,y)) s :=
    (((analytic_inv_family hz'.2.1.1 hz'.2.1.2.1).comp_of_eq hf rfl).fun_mul hG).fun_mul
      (hz'.1.1.comp_of_eq hf rfl)
  exact ((hw'.2.1.1.fun_mul (hM.comp_of_eq analyticAt_snd rfl)).fun_mul
    (analytic_inv_family hw'.1.1 hw'.1.2.1)).congr he

theorem analytic_horizontal {D : Set ℂ} (hc : IsPreconnected D) (hx : x ∈ D)
    (h₀ : AnalyticAt ℂ (fun t => G (x,t)) s)
    (ha : ∀ z ∈ D, AnalyticAt ℂ A (z,s)) (hb : ∀ z ∈ D, AnalyticAt ℂ B (z,s))
    (hg : ∀ z ∈ D, ∀ᶠ p in 𝓝 (z,s), Between (fun t => A (t,p.2)) (fun t => B (t,p.2))
      (fun t => G (t,p.2)) p.1) : ∀ z ∈ D, AnalyticAt ℂ G (z,s) := by
  let P := fun z : D => AnalyticAt ℂ G (z.val,s)
  have hs (z : D) (h : P z) : AnalyticAt ℂ (fun y => G (z.val,y)) s :=
    (show AnalyticAt ℂ G (z.val,s) from h).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht (z : D) := analytic_transfer (ha _ z.property) (hb _ z.property) (hg _ z.property)
  have hloc : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    obtain ⟨R,hR,h⟩ := ht z
    filter_upwards [(continuous_subtype_val.tendsto z).eventually (ball_mem_nhds z.val hR)] with w hw
    exact propext ⟨fun hh => h _ hw (hs w hh) _ (mem_ball_self hR),
      fun hh => h _ (mem_ball_self hR) (hs z hh) _ hw⟩
  obtain ⟨R,hR,h⟩ := ht ⟨x,hx⟩
  letI : PreconnectedSpace D := Subtype.preconnectedSpace hc
  intro z hz
  change P ⟨z,hz⟩
  rw [hloc.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨x,hx⟩]
  exact h _ (mem_ball_self hR) h₀ _ (mem_ball_self hR)

end
end ZilberPink.Coordinates.BoundaryPositivity
