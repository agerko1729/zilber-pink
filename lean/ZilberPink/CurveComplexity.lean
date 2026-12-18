import ZilberPink.Compactification
import ZilberPink.CompactOrbits
import ZilberPink.GeometryDimensions
import ZilberPink.TensorComplexity

/-!
# The detector criterion on compact curves

Compactness and the identity principle on a connected curve allow
us to dispense with the global bounded class theorem. The uniform
size bound on the detectors of maximal members is still needed.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem conclusion_iff_of_compact_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hc : AnalyticCover M Set.univ) (hk : M.ClassicallyCompact) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A := by
  have hd' : (Order.height (whole X)).toNat = 1 := by
    unfold sdim at hd
    omega
  have hs' : M.SmoothOfDim 1 := hd' ▸ hs.2
  exact V.conclusion_iff_boundedMaxima hs (M.analyticCover_of_dim_le_one hs hd.le hc)
    (V.closedTransported_of_compact_curve hs' hc hk)
    (V.finite_boundedOrbits_of_compact hs' hk) A

theorem conclusion_iff_of_projective_curve (hs : M.Smooth) (hd : sdim (whole X) = 1)
    (hc : M.ClassicallyConnected) (hp : M.Projective) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_of_compact_curve hs hd (hs.2.analyticCover hc) hp.classicallyCompact A

end ZilberPink.Coordinates.Variation
