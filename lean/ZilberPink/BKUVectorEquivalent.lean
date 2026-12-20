import ZilberPink.BKUVectorLocal
import ZilberPink.BKUVectorCompetitor

/-!
# The exact remaining digit estimate in weight zero

For the natural integral local group, the uniform bit loss
and the point height bound are equivalent. The lifting test
can also use operators chosen for each pair of vectors.
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Tensor.BKUDetector Filter Precision
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {A : Set X}

def LocalVectorBits (V : Variation M r) (A : Set X) : Prop :=
  ∃ (z : X) (H : ℕ → ℕ), Subpower atTop H id ∧
    ∀ᶠ b : ℕ in atTop, ∀ x ∈ A, let Z := M.pointsOf (fun _ => x) 0
      Z ∈ M.chartBounded b → ∃ t : V.GenericMark z Z,
        DetectsWithLoss t.group (operators t.rational) V.testFormat.1 V.testFormat.2 (H b)

theorem MarkedPointBits.localVectors (h : V.MarkedPointBits A) : V.LocalVectorBits A := by
  obtain ⟨z,H,hH,h⟩ := h
  obtain ⟨N,hN⟩ := point_detects V.weight V.label V.testFormat.1 V.testFormat.2
  refine ⟨z,fun b => N*(1+H b),(subpower_const tendsto_id N).mul
    ((subpower_const tendsto_id 1).add tendsto_id hH),?_⟩
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,hN t.polarized ht⟩

theorem LocalVectorBits.visible (h : V.LocalVectorBits A) : V.VisiblePointBits A := by
  obtain ⟨z,H,hH,h⟩ := h
  apply VisiblePointBits.of_detection z hH
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,operators t.rational,ht⟩

theorem LocalVectorBits.competitor (h : V.LocalVectorBits A) : V.CompetitorPointBits A := by
  obtain ⟨z,H,hH,h⟩ := h
  refine ⟨z,H,hH,?_⟩
  filter_upwards [h] with b hb x hx Z hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  exact ⟨t,ht.competitor⟩

theorem localVectorBits_iff_marked (hw : V.weight = 0) :
    V.LocalVectorBits A ↔ V.MarkedPointBits A :=
  ⟨fun h => h.visible.short.marked hw,MarkedPointBits.localVectors⟩

theorem competitorPointBits_iff_short (hw : V.weight = 0) :
    V.CompetitorPointBits A ↔ V.ShortPointBits A :=
  ⟨CompetitorPointBits.short,fun h => (h.marked hw).localVectors.competitor⟩

theorem visiblePointBits_iff_short (hw : V.weight = 0) :
    V.VisiblePointBits A ↔ V.ShortPointBits A :=
  ⟨VisiblePointBits.short,fun h => (h.marked hw).localVectors.visible⟩

end
end ZilberPink.Coordinates.Variation
