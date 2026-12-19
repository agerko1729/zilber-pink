import ZilberPink.MRTransport
import ZilberPink.MKAdjoint

/-!
# Based local tori in a common generic group
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X) {i x : X} {t : ℂ}

theorem based_torus_mem (hi : x ∈ (V.based hs z).patch i) (ht : t ≠ 0) :
    torusOperator V.weight V.label ((V.based hs z).H i x) t ∈ V.genericGroup z := by
  let W := V.based hs z
  let e := W.transition hi (W.covers x)
  have he : e.act '' W.markedGroup x x = W.markedGroup i x :=
    e.pointGroup_eq (W.compatibility i x x hi (W.covers x))
  have h : torusOperator W.weight W.label (W.H i x) t ∈ W.markedGroup i x :=
    torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (W.polarized _ _ hi).basis ht)
  rw [← he] at h
  obtain ⟨T, hu, hT⟩ := h
  change torusOperator W.weight W.label (W.H i x) t ∈ V.genericGroup z
  rw [← hT]
  exact V.monodromy_maps_genericGroup z e
    (V.based_transition hs z hi (W.covers x)) (V.based_markedGroup hs z x hu)

theorem quotient_based : V.LocalHodgeQuotient (V.based hs z) := by
  let W := V.based hs z
  refine ⟨rfl, fun i => ⟨i, i, MTQuotient.ofChange (V.referenceTransport z i), ?_⟩⟩
  apply (W.openPatch i i (W.covers i)).mono
  intro x hi
  have hj := V.connectedPatch_subset i hi
  let e := V.referenceTransport z i
  have he : e.l.map (starRingEnd ℂ) = e.l := by
    ext k l
    obtain ⟨q, hq⟩ := e.l_rat k l
    simp [← hq]
  have hk (p) : step W.label (W.H i x) p = e.l.mulVec '' step V.label (V.H i x) p := by
    rw [show W.H i x = _ from V.based_H hs z i x]
    exact columnSpace_mul _ _ _
  exact ⟨hj, hi, fun t _ => (intertwine_torusOperator (V.polarized _ _ hj) (W.polarized _ _ hi) he (fun p => (hk p).symm) t).symm⟩

end ZilberPink.Coordinates.Variation
