import ZilberPink.LowFamilyVertical

/-!
# Extension of moving integral monodromy over the tube
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
variable (x : B) (V : Variation (model (D.X x).P) r)

variable (E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w))

/-- A representation over a finite-index subgroup of the
whole fundamental group containing the entire vertical kernel.
The lattice of the extension may differ from the original one. -/
structure VerticalLift where
  H : Subgroup (FundamentalGroup D.Tube (D.mark x))
  contains : D.verticalGroup x ≤ H
  finite : H.FiniteIndex
  extension : E.AdjointExtension (insideRep (D.rationalVertical x E.moving.variation) H)
  unique : ∀ K : E.AdjointExtension (insideRep (D.rationalVertical x E.moving.variation) H), K = extension
  geometric : ∀ g, InClosure ℚ (range (D.rationalVertical x E.moving.variation)) (extension.matrixAction g)
  marking : IntegralRepresentation extension.matrixAction

theorem finite_iff_verticalLift : D.FiniteHodgeOrbit x V ↔ Nonempty (D.VerticalLift x V E) := by
  rw [← D.moving_orbit_iff V E,D.finite_iff_vertical]
  constructor
  · intro h
    let W := E.moving.variation
    let z := ClosedFamily.mark (D.X x).w
    obtain ⟨R,hR⟩ := W.exists_integral_monodromy_matrices z
    have he := (D.vertical_range x W).trans (W.integerPi_cast_range z ℚ R hR)
    obtain ⟨H,hn,hf,L,hu,hg,P,hp,hs,hi⟩ :=
      (E.rational_orbit_iff_geometric R hR (D.rationalVertical x W) he).mp h
    obtain ⟨R⟩ := exists_integralRepresentation L.matrixAction P hp hs
      (fun g x hx => by rw [L.matrixAction_mulVec]; exact hi g x hx)
    exact ⟨⟨H,hn,hf,L,hu,hg,R⟩⟩
  rintro ⟨P⟩
  exact traceOrbit_finite_of_le P.finite (insideRep_stable _ P.H P.contains P.extension.action P.extension.restricts)

end Family
end
end ZilberPink.Energy.Characters
