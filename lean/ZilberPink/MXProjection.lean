import ZilberPink.MXSlots

/-!
# Projection of a joint list with arbitrary pure weights

The orbit increment estimate for the original joint group
follows from strictness for projections of the pure sum.
-/

namespace ZilberPink.Coordinates.PureSlot

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f)

noncomputable def pullback (S : PureSlot N) : PureSlot M := ⟨_, S.V.pullback hf⟩

theorem pullback_End (S : PureSlot N) :
    End (pullback hf S) = WeightedVariation.pullback hf (End S) := rfl

theorem end_sublist {L : List (PureSlot M)} {K : List (PureSlot N)}
    (h : (K.map (pullback hf)).Sublist L) :
    ((K.map End).map (WeightedVariation.pullback hf)).Sublist (L.map End) := by
  have hh := h.map End
  rw [List.map_map] at hh ⊢
  exact hh

variable [IrreducibleSpace X] [IrreducibleSpace T] (hs : M.Smooth) (ht : N.Smooth)
    {L : List (PureSlot M)} {K : List (PureSlot N)}
    (h : (K.map (pullback hf)).Sublist L) {Z Y : Subvariety X}

include h hs ht in
theorem projectionRanks (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (a L Z) (a L Y) (a K (hf.imageClosure Z)) (a K (hf.imageClosure Y)) := by
  simp only [a_eq_endSum]
  exact WeightedVariation.projectionRanks_of_pullback_sublist hf hs ht (end_sublist hf h) hle

include h hs ht in
theorem increment (hle : Z ≤ Y) :
    0 ≤ a L Z - a K (hf.imageClosure Z) ∧
      a L Z - a K (hf.imageClosure Z) ≤ a L Y - a K (hf.imageClosure Y) := by
  refine ⟨?_, (projectionRanks hf hs ht h hle).increment⟩
  simp only [a_eq_endSum, sub_nonneg]
  exact (WeightedVariation.quotient_of_pullback_sublist hf (end_sublist hf h)).orbit_le_imageClosure ht Z

end ZilberPink.Coordinates.PureSlot
