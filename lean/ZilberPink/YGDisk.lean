import ZilberPink.YGCount
import ZilberPink.YGCovering
import ZilberPink.YGRegular
import ZilberPink.YDLipschitz

/-!
# Differentials and area on any lifted closed disk

The coordinate formula for the differential is only
used off the boundary circle, which has zero area.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set MeasureTheory Function Metric Filter
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {D : Disk} {g : ℂ → Ω}

structure SectionOn (A : PlaneAtlas Ω) (D : Disk) (g : ℂ → Ω) : Prop where
  continuous : Continuous g
  proj : ∀ z ∈ D.region, A.proj (g z) = z

theorem sectionOn_of_diskLift {U : Set ℂ} {π : Ω → U} (ho : IsOpen U) (hc : IsCoveringMap π)
    (L : DiskLift π D) : (ofCovering ho hc).SectionOn D L.lift := ⟨L.cont,L.proj⟩

namespace SectionOn

variable (h : A.SectionOn D g) {q : Ω → ℝ}

include h

theorem recover {x : Ω} (hx : x ∈ g '' D.region) : g (A.proj x) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [h.proj z hz]

theorem image : A.proj '' (g '' D.region) = D.region := by
  ext z
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    rwa [h.proj y hy]
  · exact fun hz => ⟨g z,mem_image_of_mem g hz,h.proj z hz⟩

theorem regular (hq : A.Regular q) : LocallyLipschitzOn D.region (q ∘ g) := by
  intro z hz
  let T := A.chart (g z)
  have hm : g z ∈ T.region := A.mem _
  have ht : z ∈ T.domain := h.proj z hz ▸ T.project hm
  obtain ⟨K,V,hV,hK⟩ := hq (g z) ht
  have hu : V ∈ 𝓝 z := by rwa [nhdsWithin_eq_nhds.mpr (T.open_domain.mem_nhds ht)] at hV
  let S := (V ∩ g ⁻¹' T.region) ∩ D.region
  have hs : S ∈ 𝓝[D.region] z :=
    inter_mem (nhdsWithin_le_nhds (inter_mem hu (h.continuous.continuousAt (T.open_image.mem_nhds hm))))
      self_mem_nhdsWithin
  have he (y : ℂ) (hy : y ∈ S) : T.lift y = g y :=
    (congrArg T.lift (h.proj _ hy.2).symm).trans (T.recover hy.1.2)
  refine ⟨K,S,hs,fun x hx y hy => ?_⟩
  change edist (q (g x)) (q (g y)) ≤ _
  rw [← he x hx,← he y hy]
  exact hK hx.1.1 hy.1.1

theorem ae_deriv (q : Ω → ℝ) :
    ∀ᵐ z ∂volume.restrict D.region, A.diff q (g z) = fderiv ℝ (q ∘ g) z := by
  have ha : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ sphere D.center D.radius := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using Measure.addHaar_sphere volume D.center D.radius
  filter_upwards [ae_restrict_mem D.measurable,ae_restrict_of_ae ha] with z hz hn
  let T := A.chart (g z)
  have hb : z ∈ ball D.center D.radius := lt_of_le_of_ne hz hn
  have he : T.lift =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds hb,h.continuous.continuousAt (T.open_image.mem_nhds (A.mem (g z)))] with y hy hm
    exact (congrArg T.lift (h.proj _ (ball_subset_closedBall hy)).symm).trans (T.recover hm)
  rw [diff,h.proj z hz]
  exact (he.fun_comp q).fderiv_eq

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω}

theorem map_area (ha : A.EuclideanArea μ) :
    (volume.restrict D.region).map g = μ.restrict (g '' D.region) := by
  have hk := D.compact.image h.continuous
  have hm := hk.isClosed.measurableSet
  have hi : InjOn A.proj (g '' D.region) :=
    fun _ hx _ hy he => (h.recover hx).symm.trans ((congrArg g he).trans (h.recover hy))
  have he := ha.map_injective (A.finite_cover hk) hm hi (hk.image A.cont).isClosed.measurableSet
  rw [h.image] at he
  have hh : g ∘ A.proj =ᵐ[μ.restrict (g '' D.region)] id := (ae_restrict_mem hm).mono fun _ hx => h.recover hx
  rw [← he,Measure.map_map h.continuous.measurable A.cont.measurable,Measure.map_congr hh,Measure.map_id]

theorem dirichlet (ha : A.EuclideanArea μ) {F : Ω → ℝ} (hm : Measurable F)
    (hf : ∀ x ∈ g '' D.region, F x = ‖A.diff q x‖^2) :
    (∫ z in D.region, ‖fderiv ℝ (q ∘ g) z‖^2) = ∫ x in g '' D.region, F x ∂μ := by
  rw [← h.map_area ha,integral_map h.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.measurable,h.ae_deriv q] with z hz hd
  rw [hf _ (mem_image_of_mem _ hz),hd]

theorem norm_deriv_le (ha : A.EuclideanArea μ) {ρ : ℂ → ℝ}
    (hd : ∀ᵐ x ∂μ.restrict (g '' D.region), ‖A.diff q x‖ ≤ ρ (A.proj x)) :
    ∀ᵐ z ∂volume.restrict D.region, ‖fderiv ℝ (q ∘ g) z‖ ≤ ρ z := by
  rw [← h.map_area ha] at hd
  filter_upwards [ae_restrict_mem D.measurable,h.ae_deriv q,ae_of_ae_map h.continuous.measurable.aemeasurable hd]
    with z hz he hb
  rwa [h.proj z hz,he] at hb

end SectionOn
end
end ZilberPink.Energy.PlaneAtlas
