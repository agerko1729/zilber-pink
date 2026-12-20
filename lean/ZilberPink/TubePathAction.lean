import ZilberPink.TubePathIsometry
import ZilberPink.SpreadInduction

/-!
# The complex action of a lift on each vertical loop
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

def act : L.H →* Mat E.s :=
  (algebraMap ℚ ℂ).mapMatrix.toMonoidHom.comp L.extension.matrixAction

def rationalChange (g : L.H) : RationalChange E.s :=
  RationalChange.ofRepresentation L.extension.matrixAction g

theorem act_det (g : L.H) : (L.act g).det ≠ 0 := (L.rationalChange g).det_left_ne_zero

abbrev center := E.moving.variation
abbrev form := E.moving.variation.Q (ClosedFamily.mark (D.X x).w)

def incl (u : (D.X x).G) : L.H :=
  ⟨D.vertical x u,L.contains ((D.splitExact x).kernelEquiv u).property⟩

theorem act_incl (u : (D.X x).G) :
    L.act (L.incl u) = E.moving.variation.loopMatrices (classicalLine _) (D.X x).w u := by
  let v := (D.splitExact x).kernelEquiv u
  let k : (D.verticalGroup x).subgroupOf L.H := ⟨L.incl u,v.property⟩
  change (L.extension.matrixAction k.val).map (algebraMap ℚ ℂ) = _
  rw [L.extension.matrixAction_restricts]
  exact D.rational_loop x _ u

theorem isometry (g : L.H) (u v : Vec E.s) :
    pairing (form (E := E)) ((L.act g).mulVec u) ((L.act g).mulVec v) = pairing (form (E := E)) u v :=
  D.isometry_of_closure x _ (L.geometric g) _ _

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
