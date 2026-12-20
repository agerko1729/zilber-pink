import ZilberPink.ConnectedEmbeddedStalk
import ZilberPink.ConnectedEmbeddedLift

/-!
# Jointly restricting the level and the algebraic period image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem ConnectedEmbeddedPoints.analytic (h : ConnectedEmbeddedPoints) : AnalyticZilberPink :=
  WeightOnePointBound.analytic (fun _ p hp W => h.arbitrary (AffinePrincipal.obj p hp) W)

/-- Universal equivalence including the singular-image clause on the
analytic side. No existence theorem for arbitrary period images is
assumed. The universal point bound is still unproved. -/
theorem analyticZilberPink_iff_connectedEmbeddedPoints :
    AnalyticZilberPink ↔ ConnectedEmbeddedPoints :=
  ⟨fun h => h.factored.connectedFactored.points,ConnectedEmbeddedPoints.analytic⟩

theorem analyticZilberPink_iff_connectedFactored :
    AnalyticZilberPink ↔ ConnectedFactoredZilberPink :=
  ⟨fun h => h.factored.connectedFactored,fun h => h.points.analytic⟩

theorem connectedFactoredZilberPink_iff_degree :
    ConnectedFactoredZilberPink ↔ PointDegreeBound :=
  analyticZilberPink_iff_connectedFactored.symm.trans analyticZilberPink_iff_degree
end
end ZilberPink.Coordinates
