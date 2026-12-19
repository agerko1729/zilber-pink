import ZilberPink.AffinePrincipalProjection
import ZilberPink.DirectImageQuotient
import ZilberPink.OrbitBoundProjection
import ZilberPink.InjectivePlotLift
import ZilberPink.PeriodOrderRepresentation

/-!
# Finite projection preserves generic immersivity after induction on the sheets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CoverProjection

open MvPolynomial
variable {A : ModelObj} {d : ℕ} (G : A.M.CoverProjection d)

def sourcePiece : SmoothPiece A (whole A.X) where
  B := G.sourceModel
  val := Subtype.val
  regular := (A.M.sameCoordinates_restrictOpen G.openU).regular
  embedding := Topology.IsEmbedding.subtypeVal
  U := G.U
  isOpen := G.openU
  range_val := by change range (Subtype.val : G.U → _) = _ ∩ univ; simp

variable {r : ℕ} (V : Variation A.M r)

theorem source_period :
    (V.pullback G.sourcePiece.regular).data.p (whole G.sourcePiece.B.X) = V.data.p (whole A.X) := by
  rw [V.pullback_period G.sourcePiece.regular A.smooth,
    G.sourcePiece.regular.imageClosure_whole (dense_iff_closure_eq.mpr G.sourcePiece.closure_range)]

theorem source_dimension : sdim (whole G.sourcePiece.B.X) = sdim (whole A.X) := by
  rw [← G.sourcePiece.regular.sdim_imageClosure_eq_of_injOn _ G.sourcePiece.embedding.injective.injOn,
    G.sourcePiece.regular.imageClosure_whole (dense_iff_closure_eq.mpr G.sourcePiece.closure_range)]

theorem project_dimension : sdim (whole G.targetModel.X) = sdim (whole G.sourceModel.X) := by
  rw [← G.project_regular.imageClosure_whole G.project_surjective.denseRange]
  exact G.project_regular.sdim_imageClosure_of_finite_fibers G.project_finite _

/-- A failure of the open codimension bound for an immersive system
persists on the hypersurface complement, with the same weight. -/
theorem bound_of_target (hp : V.data.p (whole A.X) = sdim (whole A.X))
    (h : ∀ (s : ℕ) (W : Variation G.targetModel.M s), W.weight = V.weight →
      W.data.p (whole G.targetModel.X) = sdim (whole G.targetModel.X) → W.OpenOrbitBound) :
    V.OpenOrbitBound := by
  let U : Variation G.sourceModel.M r := V.pullback G.sourcePiece.regular
  have hu : U.data.p (whole G.sourceModel.X) = sdim (whole G.sourceModel.X) :=
    (G.source_period V).trans (hp.trans G.source_dimension.symm)
  obtain ⟨y⟩ := (inferInstance : Nonempty G.targetModel.X)
  obtain ⟨q,⟨C⟩⟩ := G.project_regular.exists_directImageCharts G.project_cover
    (G.targetModel.M.point y) (G.project_finite y)
  let W := C.push U
  have hr := (C.quotient U).representation
  have hl : U.data.p (whole G.sourceModel.X) ≤ (W.pullback G.project_regular).data.p (whole G.sourceModel.X) :=
    hr.period_le G.sourceModel.smooth _
  rw [hu,W.pullback_period _ G.targetModel.smooth,G.project_regular.imageClosure_whole G.project_surjective.denseRange,
    ← G.project_dimension] at hl
  have hw := h _ W rfl (le_antisymm (W.period_le_sdim _) hl)
  have ht := hw.pullback_finite G.project_regular G.project_surjective G.project_finite
  exact Variation.openOrbitBound_of_piece G.sourcePiece ((ht.representation G.sourceModel.smooth hr).nondense hu)

end ProjectiveModel.CoverProjection
end
end ZilberPink.Coordinates
