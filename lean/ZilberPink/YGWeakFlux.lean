import ZilberPink.YGArea
import ZilberPink.YGTesting
import ZilberPink.YGUnique
import ZilberPink.YDDistribution

/-!
# Gluing positive weak Laplacians on a planar covering

Local uniqueness makes the chart measures compatible.
The lower bound is recorded on every chart.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter MeasureTheory Function
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {A : PlaneAtlas Ω} {u e : Ω → ℝ} {ν : Ω → Measure ℂ}

omit [BorelSpace Ω] in
theorem compatible_laplacian
    (h : ∀ i, Weak.Laplacian (A.chart i).domain (u ∘ (A.chart i).lift) (ν i)) : A.Compatible ν := by
  intro i j B _ hi hj
  let T := A.chart i
  let S := A.chart j
  let W := T.domain ∩ T.lift ⁻¹' S.region
  have hw : IsOpen W := T.open_domain.inter (S.open_image.preimage T.cont)
  have hs : W ⊆ S.domain := fun z hz => T.proj z hz.1 ▸ S.project hz.2
  have he : EqOn (gradient (u ∘ T.lift)) (gradient (u ∘ S.lift)) W := by
    intro z hz
    have hx : T.lift z ∈ T.region := T.mem hz.1
    have hh := (grad_eq (q := u) T hx).symm.trans (grad_eq S hz.2)
    rwa [T.proj z hz.1] at hh
  have hr := (h i).unique_on (h j) hw inter_subset_left hs he
  have ht : A.proj '' B ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T.project (hi hx),show T.lift (A.proj x) ∈ S.region by rw [T.recover (hi hx)]; exact hj hx⟩
  rw [← Measure.restrict_eq_self (ν i) ht,hr,Measure.restrict_eq_self _ ht]

theorem laplacian_glue
    (h : ∀ i, Weak.Laplacian (A.chart i).domain (u ∘ (A.chart i).lift) (ν i)) : A.Laplacian u (A.glue ν) := by
  intro i
  rw [(compatible_laplacian h).localMeasure]
  exact (h i).restrict

structure WeakFlux (A : PlaneAtlas Ω) (e : Ω → ℝ) (μ : Measure Ω) : Prop where
  parts : A.Laplacian (Weak.potential ∘ e) μ
  lower : ∀ i, (Weak.weighted volume (Weak.density (e ∘ (A.chart i).lift))).restrict (A.chart i).domain ≤
    A.localMeasure μ i

theorem exists_weakFlux (he : A.Regular e) (he' : ∀ x, 0 < e x)
    (h : ∀ i, ∃ m, Weak.Laplacian (A.chart i).domain (Weak.reciprocal ∘ e ∘ (A.chart i).lift) m) :
    ∃ μ, A.WeakFlux e μ := by
  choose m hm using h
  let ν i := Weak.potentialMeasure (e ∘ (A.chart i).lift) (m i)
  have hl : ∀ i, Weak.Laplacian (A.chart i).domain ((Weak.potential ∘ e) ∘ (A.chart i).lift) (ν i) := fun i =>
    Weak.potential_laplacian (A.chart i).open_domain (he.continuous.comp (A.chart i).cont).measurable
      (he i) (fun _ _ => he' _) (hm i)
  refine ⟨A.glue ν,laplacian_glue hl,fun i => ?_⟩
  rw [(compatible_laplacian hl).localMeasure]
  exact Measure.restrict_mono_measure (Weak.density_le _ _) _

end
end ZilberPink.Energy.PlaneAtlas
