import ZilberPink.TubePathDeck
import ZilberPink.ClosedFamilyContinuity

/-!
# The projectors and filtration on a reached fiber
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
namespace VerticalLift
variable {D} {V : Variation (model (D.X x).P) r}
    {E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w)}
    (L : D.VerticalLift x V E)

open Arcs Path.Homotopic.Quotient

variable (R S : Arrival (E := E) y) {z : punctured (D.X y).P}

open Equations.Filtered
variable (m : Persistent (E := E)) (g : L.H) (θ : Path (D.X y).w z) {K : Set (D.Loop y)}

open PuncturedLine

theorem frame_parts :
    parts E.moving.variation.label (L.frame m (R.endpoint L g θ)) =
      parts E.moving.variation.label (R.output L g θ) :=
  ClosedFamily.parts_eq_of_piece (L.frame_polarized m _).basis (R.polarized L g θ).basis
    (L.frame_piece R m g θ)

theorem frame_step (p : ℤ) :
    step E.moving.variation.label (L.frame m (R.endpoint L g θ)) p =
      (L.act g⁻¹).mulVec '' step E.moving.variation.label (ClosedFamily.along R.W θ) p :=
  (steps_eq_of_parts (L.frame_polarized m _).basis (R.polarized L g θ).basis
    (L.frame_parts R m g θ) p).trans (columnSpace_mul ..)

theorem frame_conjugate :
    parts E.moving.variation.label (L.frame m (R.endpoint L g θ)) =
      fun p => L.act g⁻¹ * parts E.moving.variation.label (ClosedFamily.along R.W θ) p * (L.act g⁻¹)⁻¹ := by
  rw [L.frame_parts]
  exact funext fun p => parts_conjugate _ _ _ p

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
