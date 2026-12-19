import ZilberPink.PeriodFactorPieces
import ZilberPink.GOMonodromy
import ZilberPink.MVCover

/-!
# Finite topological covering over the algebraic open

The two projections to common affine coordinates are
local homeomorphisms. Compactification of the graph
supplies closedness over the open.
-/

namespace ZilberPink.Coordinates.CommonProjectionOpen

open Set Segre ProjectiveModel Topology

variable {A B : ModelObj} {Y : Subvariety (A.product B).X} (P : CommonProjectionOpen A B Y)

theorem localHomeomorph : IsLocalHomeomorph P.regular_toBase.onPoints := by
  let C := P.sourcePiece.B.M
  let D := P.basePiece.B.M
  let k := index P.i P.j
  let q := fun t => index (P.q t) P.j
  have hd (x : P.basePiece.B.X) : D.HasSectionAt x P.i P.q :=
    A.M.section_of_coordinateTest P.isOpen x rfl (P.base x.property.1)
  have hc (x : P.sourcePiece.B.X) : C.HasSectionAt x k q :=
    (A.product B).M.section_of_coordinateTest P.isOpen_preimage x P.dimension (P.source x.property)
  have he : (D.project P.i P.q ∘ D.value) ∘ P.regular_toBase.onPoints = C.project k q ∘ C.value := by
    funext x
    let t := C.value x
    exact (A.M.segre_project_left B.M P.i P.j P.q (P.sourcePiece.val t) (P.source t.property).1).symm
  have hl : IsLocalHomeomorph ((D.project P.i P.q ∘ D.value) ∘ P.regular_toBase.onPoints) := by
    rw [he]
    exact C.project_localHomeomorph k q hc
  exact hl.of_comp (D.project_localHomeomorph P.i P.q hd) P.regular_toBase.onPoints.continuous

theorem covering : IsCoveringMap P.regular_toBase.onPoints := by
  refine (A.product B).covering_of_graph_boundary A (A.M.regular_fst B.M) Y P.sourcePiece.regular
    P.basePiece.regular P.regular_toBase P.sourceEmbedding P.basePiece.embedding.injective (fun _ => rfl) ?_ ?_ P.localHomeomorph
  · rw [P.sourcePiece.range_val,P.baseRange,inter_comm]
    rfl
  rw [P.baseRange]
  exact P.boundary

theorem index_left {r : ℕ} (V : Variation A.M r) (h : ∀ t, (P.toBase ⁻¹' {t}).Finite)
    (x : P.sourcePiece.B.X) :
    ((V.pullback P.regular_left).monodromyGroup x).relIndex (V.monodromyGroup (P.left x)) ≠ 0 ∧
      ((V.pullback P.regular_left).monodromyGroup x).relIndex (V.monodromyGroup (P.left x)) ≤
        (P.toBase ⁻¹' {P.toBase x}).ncard := by
  have he := V.pullback_monodromyGroup_eq P.basePiece.regular A.smooth (P.baseRange.symm ▸ P.isOpen)
    P.baseEmbedding (P.toBase x)
  have hc := (V.pullback P.basePiece.regular).pullback_monodromy_relIndex_le P.regular_toBase P.covering x (h _)
  rw [he] at hc
  exact hc

end ZilberPink.Coordinates.CommonProjectionOpen
