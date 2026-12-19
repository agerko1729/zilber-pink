import ZilberPink.YGAtlas
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measures in the planar charts of a covering

Only the area in the local charts is prescribed.
A finite subdivision suffices over compact subsets.
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set MeasureTheory

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] (A : PlaneAtlas Ω) {B : Set Ω}

def FinitelyCovered (B : Set Ω) : Prop :=
  ∃ s : Finset Ω, B ⊆ ⋃ i ∈ s, (A.chart i).region

theorem finite_cover (hB : IsCompact B) : A.FinitelyCovered B :=
  hB.elim_finite_subcover (fun i => (A.chart i).region) (fun i => (A.chart i).open_image)
    (fun x _ => mem_iUnion_of_mem x (A.mem x))

variable {A}

theorem FinitelyCovered.mono {C : Set Ω} (h : A.FinitelyCovered B) (hs : C ⊆ B) : A.FinitelyCovered C :=
  h.imp fun _ hh => hs.trans hh

variable [MeasurableSpace Ω] [BorelSpace Ω]

theorem FinitelyCovered.induction (h : A.FinitelyCovered B) (hm : MeasurableSet B)
    {P : Set Ω → Prop} (he : P ∅)
    (hl : ∀ i S, S ⊆ B → MeasurableSet S → S ⊆ (A.chart i).region → P S)
    (ha : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → P S → P T → P (S ∪ T)) : P B := by
  classical
  obtain ⟨s,hs⟩ := h
  suffices ∀ T, T ⊆ B → MeasurableSet T → (T ⊆ ⋃ i ∈ s, (A.chart i).region) → P T by
    exact this B Subset.rfl hm hs
  clear hs
  induction s using Finset.induction with
  | empty =>
    intro T _ _ ht
    have : T = ∅ := by simpa using ht
    rwa [this]
  | @insert i s _ ih =>
    intro T ht hT hcov
    let C := (A.chart i).region
    have hc : MeasurableSet C := (A.chart i).open_image.measurableSet
    have hu : T \ C ⊆ ⋃ j ∈ s, (A.chart j).region := by
      rintro x ⟨hx,hx'⟩
      obtain ⟨j,hj,hh⟩ := mem_iUnion₂.mp (hcov hx)
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hx' hh).elim
      · exact mem_iUnion₂_of_mem hj hh
    have hd : Disjoint (T ∩ C) (T \ C) := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
    rw [← inter_union_diff T C]
    exact ha _ _ (hT.inter hc) (hT.diff hc) hd (hl i _ (inter_subset_left.trans ht) (hT.inter hc) inter_subset_right)
      (ih _ (diff_subset.trans ht) (hT.diff hc) hu)

variable (A) (μ : Measure Ω)

def localMeasure (i : Ω) : Measure ℂ := (μ.restrict (A.chart i).region).map A.proj

def EuclideanArea : Prop := ∀ i, A.localMeasure μ i = volume.restrict (A.chart i).domain

variable {A μ} {i : Ω}

theorem image_measurable (hm : MeasurableSet B) (hi : B ⊆ (A.chart i).region) :
    MeasurableSet (A.proj '' B) := by
  rw [(A.chart i).image_eq hi]
  exact (A.chart i).open_domain.measurableSet.inter (hm.preimage (A.chart i).cont.measurable)

theorem map_restrict (hm : MeasurableSet B) (hi : B ⊆ (A.chart i).region) :
    (μ.restrict B).map A.proj = (A.localMeasure μ i).restrict (A.proj '' B) := by
  have hs := image_measurable hm hi
  have he : A.proj ⁻¹' (A.proj '' B) ∩ (A.chart i).region = B := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      rwa [← (A.chart i).injective (hi hy) hx he]
    · exact fun hx => ⟨⟨x,hx,rfl⟩,hi hx⟩
  rw [localMeasure,Measure.restrict_map A.cont.measurable hs,
    Measure.restrict_restrict (hs.preimage A.cont.measurable),he]

theorem EuclideanArea.map_restrict (h : A.EuclideanArea μ) (hm : MeasurableSet B)
    (hi : B ⊆ (A.chart i).region) : (μ.restrict B).map A.proj = volume.restrict (A.proj '' B) := by
  rw [PlaneAtlas.map_restrict hm hi,h i,Measure.restrict_restrict_of_subset]
  rintro _ ⟨x,hx,rfl⟩
  exact (A.chart i).project (hi hx)

theorem transfer {ν : Measure ℂ} (hm : MeasurableSet B) (hs : (μ.restrict B).map A.proj = ν)
    {f : ℂ → ℝ} {F : Ω → ℝ} (hf : Integrable f ν) (he : ∀ x ∈ B, F x = f (A.proj x)) :
    IntegrableOn F B μ ∧ (∫ x in B, F x ∂μ) = ∫ z, f z ∂ν := by
  subst ν
  have he' : F =ᵐ[μ.restrict B] f ∘ A.proj := (ae_restrict_mem hm).mono he
  exact ⟨(hf.comp_measurable A.cont.measurable).congr he'.symm,
    (integral_congr_ae he').trans (integral_map A.cont.measurable.aemeasurable hf.aestronglyMeasurable).symm⟩

end
end ZilberPink.Energy.PlaneAtlas
