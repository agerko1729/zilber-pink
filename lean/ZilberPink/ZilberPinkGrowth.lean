import ZilberPink.JointGrowthLists
import ZilberPink.IntegerCertificateFinite
import ZilberPink.AlgebraicZilberPink

/-!
# The remaining growth estimate for Zilber–Pink
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Fuchsian.Infinitesimal.Equations.Filtered.IntegerCertificate

/-- A direct equivalence on complex bases. The lower bound for
joint Hodge orbit dimensions on dense samples remains open. -/
theorem algebraicZilberPink_iff_growth :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ JointGrowth.ComplexLists (fun _ => 0) := by
  rw [algebraicZilberPink_iff_analytic,JointGrowth.analyticZilberPink_iff_linear]

/-- Finite minor tests, one per eligible relation ideal, suffice to
restrict the ambient bases in the growth estimate to rational opens.
The inputs inside those bases can still be complex. -/
theorem analyticZilberPink_iff_rationalGrowth (h : GeneratorTest)
    {f : ℕ → ℕ} (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ JointGrowth.RationalGrowth False f :=
  (TubeModel.analyticZilberPink_iff_rational_of_integral_traces (integral_iff_generators.mpr h)).trans
    (JointGrowth.rationalPointTest_iff hf)
end
end ZilberPink.Coordinates
