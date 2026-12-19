import ZilberPink.ABHBoundary
import ZilberPink.ABARealization
import ZilberPink.ABCCompare
import ZilberPink.ABDDescent

/-!
# Comparing interior and boundary in weight zero

The two estimates below concern stable systems only.
The arithmetic test ranging over subvarieties does not
require knowing any of the optima in advance.
-/

namespace ZilberPink.Coordinates

/-- Actual interior displacement and intrinsic height estimates
for systems with full infinitesimal monodromy, together with
the separate affine comparison at projective boundary limits. -/
def FullLieEstimates : Prop :=
  ∀ (B : ModelObj), B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
    W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
      W.V.HasDisplacedPatches Set.univ ∧ W.V.HasIntrinsicEstimate Set.univ ∧
        B.BoundaryComparison W.V Set.univ

theorem fullLieEstimates_of_interior_boundary
    (h : ∀ (B : ModelObj), B.M.StableOverAlgebraics → ∀ (W : WeightedVariation B.M 0) (z : B.X),
      W.V.FullMonodromyLie B.smooth z → 4 ≤ W.r → 2 ≤ W.V.data.a (whole B.X) →
        W.V.InteriorEstimates ∧ (¬B.M.ClassicallyCompact → B.BoundaryComparison W.V Set.univ)) :
    FullLieEstimates := by
  intro B hB W z hw hr hd
  obtain ⟨h,h'⟩ := h B hB W z hw hr hd
  refine ⟨h.displaced B.smooth hB _,h.height,?_⟩
  by_cases hk : B.M.ClassicallyCompact
  · haveI := B.M.compactSpace_points_iff.mpr hk
    exact B.boundaryComparison_of_compact W.V Set.univ isCompact_univ
  exact h' hk

theorem FullLieEstimates.arithmetic (h : FullLieEstimates) : FullLieArithmeticOn (fun _ => True) := by
  intro B _ hB W z hw hr hd A hA
  obtain ⟨hp,hh,hb⟩ := h B hB W z hw hr hd
  have hi := Set.subset_univ A
  exact ((hb.mono hi).finite_descent hB hA (hp.mono hi) (hh.mono hi)).1

theorem FullLieEstimates.finiteOptima (h : FullLieEstimates) (B : ModelObj) (hB : B.M.StableOverAlgebraics)
    {r : ℕ} (V : Variation B.M r) : V.FiniteOptima :=
  h.arithmetic.finiteOptima projectivePowersClosed_all B trivial hB V

theorem FullLieEstimates.arithmeticFiniteness (h : FullLieEstimates) (hr : FullLieRepresentability)
    (hg : NoncompactGeometry) : ArithmeticFiniteness :=
  arithmeticFiniteness_of_representability hr h.arithmetic hg

end ZilberPink.Coordinates
