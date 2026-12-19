import ZilberPink.YGMeasure

/-!
# Gluing compatible planar measures

The supremum of the chart measures has the prescribed
restrictions even when the atlas is uncountable.
-/

namespace ZilberPink.Energy.PlaneAtlas

open MeasureTheory Set Filter

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (A : PlaneAtlas Ω) (ν : Ω → Measure ℂ)

def patchMeasure (i : Ω) : Measure Ω := ((ν i).restrict (A.chart i).domain).map (A.chart i).lift

def glue : Measure Ω := ⨆ i, A.patchMeasure ν i

def Compatible : Prop := ∀ i j B, MeasurableSet B → B ⊆ (A.chart i).region → B ⊆ (A.chart j).region →
  ν i (A.proj '' B) = ν j (A.proj '' B)

theorem patchMeasure_apply (i : Ω) {B : Set Ω} (hB : MeasurableSet B) :
    A.patchMeasure ν i B = ν i (A.proj '' (B ∩ (A.chart i).region)) := by
  let T := A.chart i
  have he : T.lift ⁻¹' B ∩ T.domain = A.proj '' (B ∩ T.region) := by
    rw [T.image_eq inter_subset_right]
    ext z
    exact ⟨fun h => ⟨h.2,h.1,T.mem h.2⟩,fun h => ⟨h.2.1,h.1⟩⟩
  rw [patchMeasure,Measure.map_apply T.cont.measurable hB,Measure.restrict_apply (hB.preimage T.cont.measurable),he]

theorem patchMeasure_restrict (i : Ω) :
    (A.patchMeasure ν i).restrict (A.chart i).region = A.patchMeasure ν i := by
  have hi : MeasurableSet (A.chart i).region := (A.chart i).open_image.measurableSet
  ext1 B hB
  rw [Measure.restrict_apply hB,A.patchMeasure_apply ν i (hB.inter hi),
    A.patchMeasure_apply ν i hB,inter_assoc,inter_self]

variable {A ν}

theorem Compatible.glue_restrict (h : A.Compatible ν) (i : Ω) :
    (A.glue ν).restrict (A.chart i).region = A.patchMeasure ν i := by
  let U := (A.chart i).region
  have hU : MeasurableSet U := (A.chart i).open_image.measurableSet
  have hh (j : Ω) : (A.patchMeasure ν j).restrict U ≤ A.patchMeasure ν i := by
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.restrict_apply hB,A.patchMeasure_apply ν j (hB.inter hU),A.patchMeasure_apply ν i hB,
      h j i (B ∩ U ∩ (A.chart j).region) ((hB.inter hU).inter (A.chart j).open_image.measurableSet)
        inter_subset_right (inter_subset_left.trans inter_subset_right)]
    exact measure_mono (image_mono inter_subset_left)
  have hu : A.glue ν ≤ A.patchMeasure ν i + (⊤ : Measure Ω).restrict Uᶜ := by
    refine iSup_le fun j => ?_
    calc
      _ = (A.patchMeasure ν j).restrict U + (A.patchMeasure ν j).restrict Uᶜ :=
        (Measure.restrict_add_restrict_compl hU).symm
      _ ≤ _ := add_le_add (hh j) (Measure.restrict_mono_measure le_top _)
  have hl := Measure.restrict_mono_measure hu U
  rw [Measure.restrict_add,A.patchMeasure_restrict ν i,Measure.restrict_restrict hU,
    inter_compl_self,Measure.restrict_empty,add_zero] at hl
  refine le_antisymm hl ?_
  rw [← A.patchMeasure_restrict ν i]
  exact Measure.restrict_mono_measure (le_iSup (A.patchMeasure ν) i) U

theorem Compatible.localMeasure (h : A.Compatible ν) (i : Ω) :
    A.localMeasure (A.glue ν) i = (ν i).restrict (A.chart i).domain := by
  let T := A.chart i
  have he : A.proj ∘ T.lift =ᵐ[(ν i).restrict T.domain] id :=
    (ae_restrict_mem T.open_domain.measurableSet).mono T.proj
  rw [PlaneAtlas.localMeasure,h.glue_restrict,patchMeasure,Measure.map_map A.cont.measurable T.cont.measurable,
    Measure.map_congr he,Measure.map_id]

def area (A : PlaneAtlas Ω) : Measure Ω := A.glue fun _ => volume

theorem euclidean_area (A : PlaneAtlas Ω) : A.EuclideanArea A.area :=
  (show A.Compatible (fun _ => volume) from fun _ _ _ _ _ _ => rfl).localMeasure

end
end ZilberPink.Energy.PlaneAtlas
