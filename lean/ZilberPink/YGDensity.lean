import ZilberPink.YGSublevel
import ZilberPink.YGCompact

/-!
# Local bounds for the differential of log energy
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter MeasureTheory Function
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]
  {A : PlaneAtlas Ω} {μ : Measure Ω} {e : Ω → ℝ} {ρ : ℂ → ℝ}

theorem gradientBound_of_charts (ha : A.EuclideanArea μ)
    (h : ∀ i K, IsCompact K → K ⊆ (A.chart i).domain →
      ∀ᵐ z ∂volume.restrict K, ‖fderiv ℝ (Real.log ∘ e ∘ (A.chart i).lift) z‖ ≤ ρ z) :
    A.GradientBound μ e ρ := by
  intro B hb
  refine ae_compact (A := A) hb fun i K hk hs => ?_
  have ht : A.proj '' K ⊆ (A.chart i).domain := by rintro _ ⟨x,hx,rfl⟩; exact (A.chart i).project (hs hx)
  have hd := h i _ (hk.image A.cont) ht
  have hm := hk.isClosed.measurableSet
  rw [← ha.map_restrict hm hs] at hd
  filter_upwards [ae_restrict_mem hm,ae_of_ae_map A.cont.measurable.aemeasurable hd] with x hx hd'
  rw [diff_eq (A.chart i) (hs hx)]
  exact hd'

omit [BorelSpace Ω] [T2Space Ω] in
theorem gradientBound_of_local_lipschitz (hp : ∀ x, 0 < e x) (hr : ∀ x, 0 ≤ ρ (A.proj x))
    (h : ∀ x (L : NNReal), ρ (A.proj x) < L → ∃ V ∈ 𝓝 (A.proj x),
      LipschitzOnWith L (Real.log ∘ e ∘ (A.chart x).lift) V) :
    A.Regular e ∧ A.GradientBound μ e ρ := by
  have hl : A.Regular (Real.log ∘ e) := by
    intro i z hz
    let x := (A.chart i).lift z
    have he : A.proj x = z := (A.chart i).proj z hz
    let L : NNReal := ⟨ρ (A.proj x)+1,by linarith [hr x]⟩
    obtain ⟨V,hV,hK⟩ := h x L (lt_add_one _)
    have hh := (A.chart i).agree (A.chart x) ((A.chart i).mem hz) (A.mem x)
    rw [he] at hV hh
    let W := {w | (A.chart i).lift w = (A.chart x).lift w}
    refine ⟨L,V ∩ W,nhdsWithin_le_nhds (inter_mem hV hh),fun a ha b hb => ?_⟩
    change edist (Real.log (e ((A.chart i).lift a))) (Real.log (e ((A.chart i).lift b))) ≤ _
    rw [ha.2,hb.2]
    exact hK ha.1 hb.1
  have he : Real.exp ∘ Real.log ∘ e = e := funext fun x => Real.exp_log (hp x)
  refine ⟨he ▸ hl.comp (fun _ => Real.contDiff_exp.contDiffAt),fun _ _ => .of_forall fun x => ?_⟩
  by_contra! hn
  obtain ⟨r,h₁,h₂⟩ := exists_between hn
  let L : NNReal := ⟨r,(hr x).trans h₁.le⟩
  obtain ⟨V,hV,hlip⟩ := h x L h₁
  exact h₂.not_ge (norm_fderiv_le_of_lipschitzOn ℝ hV hlip)

end ZilberPink.Energy.PlaneAtlas
