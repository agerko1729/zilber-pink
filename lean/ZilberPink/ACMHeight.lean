import ZilberPink.ACGCompare
import ZilberPink.ACMPacket

/-!
# Polynomial height from graded packet estimates

The dyadic representations, line comparison and packet
estimates are supplied at the single degree of the
coefficient test. This theorem does not construct the
arithmetic representations or measurements.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor DyadicOrbit.MatrixRows DyadicOrbit.SubspaceDetection
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X)

def PacketMarkings : Prop :=
  ∃ (s : ∀ i, V.GenericMark z (Z i)) (Γ : ℕ → Type) (_ : ∀ i, Group (Γ i))
    (τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) ℤ_[2]),
      (∀ᶠ i in (I : Filter ℕ), LineComparison (τ i) V.weight V.label (s i).frame V.rowDegree) ∧
      Packet.Comparison I u (fun i => coefficientAction (τ i) V.rowDegree)

def HasHeightPackets : Prop :=
  ∃ z : X, ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
    (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
    Subpower I (M.chartCost ∘ Z) u → V.PacketMarkings z I u Z

variable {V z I u Z}

theorem PacketMarkings.compared (h : V.PacketMarkings z I u Z) : V.ComparedMarkings z I u Z := by
  obtain ⟨s,Γ,g,τ,hc,hp⟩ := h
  letI := g
  exact ⟨s,Γ,g,τ,hc,hp.markers⟩

theorem HasHeightPackets.comparison (h : V.HasHeightPackets) : V.HasHeightComparison := by
  obtain ⟨z,h⟩ := h
  exact ⟨z,fun I u Z hi hu hz hc => (h I u Z hi hu hz hc).compared⟩

theorem HasHeightPackets.polynomial (h : V.HasHeightPackets) (hs : M.Smooth) :
    ∃ N : ℕ, ∀ Z : Subvariety X, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := h.comparison.polynomial hs

end
end ZilberPink.Coordinates.Variation
