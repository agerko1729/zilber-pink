import ZilberPink.ABAArithmetic
import ZilberPink.ABDDescent
import ZilberPink.AAWEstimate

/-!
# Compact comparison hypotheses on weight-zero systems alone

The target variation can have arbitrary weight and need not
have full monodromy. The comparison hypotheses are imposed
only on full-monodromy systems in a range of ranks.
-/

namespace ZilberPink.Coordinates

/-- These two hypotheses do not ask which subvarieties are optimal.
The height estimate applies to all arithmetic subvarieties of
the given smooth compact model. -/
def CompactFullLieEstimates : Prop :=
  ∀ (B : ModelObj), B.M.ClassicallyCompact → B.M.StableOverAlgebraics →
    ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
      4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
      W.V.HasDisplacedPatches Set.univ ∧ ∃ N : ℕ, ∀ Z : Subvariety B.X,
        Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) → W.V.intrinsicHeight Z ≤ (2 + B.M.chartCost Z)^N

theorem CompactFullLieEstimates.arithmetic (h : CompactFullLieEstimates) :
    FullLieArithmeticOn (fun B => B.M.ClassicallyCompact) := by
  intro B hk hB W z hw hr hd A hA
  obtain ⟨hp,N,he⟩ := h B hk hB W z hw hr hd
  exact (hp.mono (Set.subset_univ A)).finite B.smooth hB hk hA
    ((W.V.hasIntrinsicEstimate_iff_polynomial A).mpr ⟨N,fun Z _ => he Z⟩)

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) (hk : B.M.ClassicallyCompact)
    {r : ℕ} (V : Variation B.M r)

include hB hk in
theorem CompactFullLieEstimates.finiteOptima (h : CompactFullLieEstimates) : V.FiniteOptima :=
  h.arithmetic.finiteOptima projectivePowersClosed_compact B hk hB V

include hB hk in
theorem CompactFullLieEstimates.domainConclusion (h : CompactFullLieEstimates)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) : V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima B.smooth hΓ (V.domainGeometry_compact B.smooth hΓ hl hk)
    (h.finiteOptima B hB hk V)

end ZilberPink.Coordinates
