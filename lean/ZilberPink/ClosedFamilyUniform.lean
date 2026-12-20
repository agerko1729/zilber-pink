import ZilberPink.ClosedFamilyLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Uniform convergence of adapted holomorphic frames preserves the
first-order horizontal equations. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α : Type} {l : Filter α} [l.NeBot] {U : Set ℂ} {x : ℂ}

theorem continuous_limit {T : Type} [TopologicalSpace T] [RegularSpace T] {F : α → ℂ → T} {G : ℂ → T}
    (ht : ∀ᶠ z in 𝓝 x, Tendsto (fun i => F i z) l (𝓝 (G z)))
    (hu : Tendsto (fun t : α × ℂ => F t.1 t.2) (l ×ˢ 𝓝 x) (𝓝 (G x))) : ContinuousAt G x := by
  intro S hS
  obtain ⟨K,hK,hc,he⟩ := exists_mem_nhds_isClosed_subset hS
  obtain ⟨V,hV,hf⟩ := mem_prod_iff_right.mp (hu.eventually hK)
  change ∀ᶠ z in 𝓝 x, G z ∈ S
  filter_upwards [ht,hV] with z hz hz'
  exact he (hc.mem_of_tendsto hz (hf.mono fun _ hi => hi z hz'))

theorem analytic_limit {F : α → ℂ → ℂ} {G : ℂ → ℂ} (ho : IsOpen U) (hx : x ∈ U)
    (hf : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) U)
    (hg : ∀ z ∈ U, ContinuousAt G z)
    (hu : ∀ z ∈ U, Tendsto (fun t : α × ℂ => F t.1 t.2) (l ×ˢ 𝓝 z) (𝓝 (G z))) :
    AnalyticAt ℂ G x ∧ Tendsto (fun i => deriv (F i) x) l (𝓝 (deriv G x)) := by
  have hh : TendstoLocallyUniformlyOn F G l U := ho.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    fun z hz => (((hg z hz).tendsto.comp tendsto_snd).prodMk_nhds (hu z hz)).mono_right (nhds_le_uniformity _)
  have hd := hf.mono fun _ hi => hi.differentiableOn
  exact ⟨(hh.differentiableOn hd ho).analyticAt (ho.mem_nhds hx),(hh.deriv hd ho).tendsto_at hx⟩

variable {F H : α → ℂ → Mat r} {G B : ℂ → Mat r}

private theorem centered (h : AnalyticAt ℂ G x) (v : Vec 1) (i j : Fin r) :
    tangent (G ∘ center x) v i j = fderiv ℂ (center x) 0 v * deriv (fun t => G t i j) x := by
  have hd : DifferentiableAt ℂ (fun t => G t i j) (center x 0) := by
    rw [center_zero]
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h i) j).differentiableAt
  change fderiv ℂ ((fun t => G t i j) ∘ center x) 0 v = _
  rw [fderiv_comp 0 hd (analytic_center x).differentiableAt,center_zero,ContinuousLinearMap.comp_apply,
    fderiv_eq_smul_deriv,smul_eq_mul]

theorem frame_limit (ho : IsOpen U) (hx : x ∈ U)
    (hf : ∀ᶠ k in l, AnalyticOnNhd ℂ (F k) U ∧ HorizontalFrame a (H k ∘ center x) (F k ∘ center x))
    (he : ∀ᶠ t in 𝓝 x, (G t).det ≠ 0 ∧ ∀ p, step a (G t) p = step a (B t) p)
    (ht : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (G z)))
    (hu : ∀ z ∈ U, Tendsto (fun t : α × ℂ => F t.1 t.2) (l ×ˢ 𝓝 z) (𝓝 (G z))) :
    HorizontalFrame a (B ∘ center x) (G ∘ center x) := by
  have hv (i j : Fin r) : AnalyticAt ℂ (fun z => G z i j) x ∧
      Tendsto (fun k => deriv (fun z => F k z i j) x) l (𝓝 (deriv (fun z => G z i j) x)) := by
    apply analytic_limit ho hx
    · exact hf.mono fun _ h z hz => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (h.1 z hz) i) j
    · intro z hz
      have hk := continuous_limit ((ho.eventually_mem hz).mono fun t ht' => ht t ht') (hu z hz)
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hk i) j
    exact fun z hz => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hu z hz) i) j
  have ha : AnalyticAt ℂ G x := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hv i j).1
  have hd := he.self_of_nhds.1
  have hI : ContinuousAt (fun A : Mat r => A⁻¹) (G x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  refine ⟨fun i j => (hv i j).1.comp_of_eq (analytic_center x) (center_zero x),
    (tendsto_center x).eventually he,fun v j => ?_⟩
  simp only [Function.comp_apply,center_zero]
  apply (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hd) _ _).mpr
  intro i hi
  have hh : Tendsto (fun k => tangent (F k ∘ center x) v) l (𝓝 (tangent (G ∘ center x) v)) := by
    refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun c => ?_
    rw [centered ha]
    exact ((hv b c).2.const_mul _).congr' (hf.mono fun k hk => (centered (hk.1 x hx) v b c).symm)
  have hl := (hI.tendsto.comp (ht x hx)).mul hh
  change ((G x)⁻¹ * tangent (G ∘ center x) v) i j = 0
  apply isClosed_singleton.mem_of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl i) j)
  filter_upwards [hf] with k hk
  have h := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hk.2.flags.self_of_nhds.1) _ _).mp (hk.2.horizontal v j) i hi
  simp only [Function.comp_apply,center_zero] at h
  exact h

end
end ZilberPink.Coordinates.ClosedFamily
