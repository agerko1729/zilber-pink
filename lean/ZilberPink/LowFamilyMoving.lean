import ZilberPink.LowFamilyFull
import ZilberPink.LowFamilyTransport
import ZilberPink.MOFull

/-!
# Finite geometric orbit for arbitrary integral variations at nonexceptional parameters
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable (V : Variation (model (D.X x).P) r)

theorem moving_orbit_iff (J : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)) :
    D.FiniteHodgeOrbit x J.moving.variation ↔ D.FiniteHodgeOrbit x V := by
  have h := J.finite_integer_moving_iff (OrdinaryTrace.onModel (D.X x).w (D.action x))
  exact (OrdinaryTrace.plane_iff (D.X x).w J.moving.variation (D.action x)).symm.trans
    (h.trans (OrdinaryTrace.plane_iff (D.X x).w V (D.action x)))

/-- Rank, weight, Hodge indices and fixed factors are unrestricted.
The exceptional set depends only on the two dimensions. -/
theorem finite_hodge_off_low [LocPathConnectedSpace B] (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) (E : Patch (fun z => (D.X z).P) x k n l) (he : E.D.g E.b ∉ lowTuples n k) :
    D.FiniteHodgeOrbit x V := by
  obtain ⟨J⟩ := V.exists_monodromySplit_smooth (smooth _) (ClosedFamily.mark (D.X x).w)
  exact (D.moving_orbit_iff V J).mp (D.finite_hodge_full hm hx ha E he J.fullLie)

end Family
end
end ZilberPink.Energy.Characters
