import ZilberPink.ABCCompare
import ZilberPink.ABDEstimates

/-!
# Consequences of the interior estimates

These are conditional on arithmetic estimates for full
monodromy in weight zero. The arbitrary complex closed
subsets tested in FiniteOptima need no field of definition.
The ambient model in the conclusion must still be stable.
-/

namespace ZilberPink.Coordinates

/-- An arithmetic hypothesis on compact bases. The Lie
condition concerns the full point group at a generic point. -/
def CompactInteriorEstimates : Prop :=
  ∀ (B : ModelObj), B.M.ClassicallyCompact → B.M.StableOverAlgebraics →
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) → W.V.InteriorEstimates

theorem CompactInteriorEstimates.fullLie (h : CompactInteriorEstimates) : CompactFullLieEstimates := by
  intro B hk hB W z hw hr hd
  obtain he := h B hk hB W z hw hr hd
  obtain ⟨N,hN⟩ := (W.V.hasIntrinsicEstimate_iff_polynomial Set.univ).mp he.height
  exact ⟨he.displaced B.smooth hB _,N,fun Z => hN Z (Set.subset_univ _)⟩

variable (h : CompactInteriorEstimates) (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    (hk : B.M.ClassicallyCompact) {r : ℕ} (V : Variation B.M r)
include h hB hk

theorem CompactInteriorEstimates.finiteOptima : V.FiniteOptima :=
  h.fullLie.finiteOptima B hB hk V

theorem CompactInteriorEstimates.domainConclusion
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) : V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  h.fullLie.domainConclusion B hB hk V hΓ hl

end ZilberPink.Coordinates
