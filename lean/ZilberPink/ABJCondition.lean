import ZilberPink.ABJRank
import ZilberPink.ABFEstimate
import ZilberPink.ABHEstimates

/-!
# Equivalent forms of the interior comparison

With the height and section estimates in place, bounding
the orders of vanishing has the strength of the rank
hypothesis. Neither is asserted here for a general system.
-/

namespace ZilberPink.Coordinates

open Filter
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem Variation.jetEstimates_iff_interiorEstimates (V : Variation M r)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) : V.JetEstimates ↔ V.InteriorEstimates := by
  refine ⟨fun h => h.interior hs hM,fun h => ?_⟩
  obtain ⟨N,hN⟩ := (V.hasIntrinsicEstimate_iff_polynomial Set.univ).mp h.height
  refine ⟨⟨N,fun Z => hN Z (Set.subset_univ _)⟩,fun x => ?_⟩
  obtain ⟨d,L,D,hp⟩ := h.patch x
  refine ⟨d,L,D,fun I u hi hu b => ?_⟩
  obtain ⟨g,hg,hf,hr⟩ := hp I u hi hu (max 0 b)
  have ht : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨(le_max_left _ _).trans hg.le,hu⟩
  refine ⟨g,(le_max_right _ _).trans_lt hg,hf,fun y hy => ?_⟩
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hM ht hy
  have he := D.lowDetectorSection_of_small hs hM ht hy P.close P.gap P.N P.B h.height hf
  have hc := D.containment_of_lowSection hM ht hy P.close P.gap P.N P.B he
  exact (P.rankBound_iff_jetBounds hs hM ht hy hc).mp (hr y hy z P)

theorem compactJetEstimates_iff_interiorEstimates : CompactJetEstimates ↔ CompactInteriorEstimates :=
  ⟨CompactJetEstimates.interior,fun h B hk hB W z hw hr hd =>
    (W.V.jetEstimates_iff_interiorEstimates B.smooth hB).mpr (h B hk hB W z hw hr hd)⟩

/-- Both kinds of limits in projective space have to be
treated. Only systems in the reduced range are tested. -/
def FullLieJetEstimates : Prop :=
  ∀ (B : ModelObj), B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
    W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
      W.V.JetEstimates ∧ (¬B.M.ClassicallyCompact → B.BoundaryComparison W.V Set.univ)

theorem FullLieJetEstimates.fullLie (h : FullLieJetEstimates) : FullLieEstimates := by
  apply fullLieEstimates_of_interior_boundary
  intro B hB W z hw hr hd
  obtain ⟨hi,hb⟩ := h B hB W z hw hr hd
  exact ⟨hi.interior B.smooth hB,hb⟩

/-- Conditional reduction. All three premises remain open. -/
theorem arithmeticFiniteness_of_jetEstimates
    (hr : FullLieRepresentability) (he : FullLieJetEstimates) (hg : NoncompactGeometry) :
    ArithmeticFiniteness := he.fullLie.arithmeticFiniteness hr hg

end ZilberPink.Coordinates
