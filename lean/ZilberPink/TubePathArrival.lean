import ZilberPink.TubeModelPossible
import ZilberPink.TubePathAction
import ZilberPink.TubePathExit
import ZilberPink.TransportAdjointFull
import ZilberPink.MultisectionKernel

/-!
# Moving monodromy at an arbitrary reachable marking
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

def Supported : Prop :=
  D.hodgeSheet x E.moving.variation ∈ interior (D.possible 0 E.moving.variation.label (form (E := E)))

structure Arrival (y : B) where
  χ : (D.X y).G → Mat E.s
  α : D.Across (E.moving.variation.loopMatrices (classicalLine _) (D.X x).w : _ → _) χ
  W : Variation (model (D.X y).P) E.s
  repr : D.represents ⟨y,χ⟩ 0 E.moving.variation.label (form (E := E)) W

variable (R : Arrival (E := E) y)

def Arrival.arc : Arc (D.mark x) (D.mark y) := D.key R.α

theorem Arrival.full : R.W.FullMonodromyLie (smooth _) (ClosedFamily.mark (D.X y).w) := by
  apply E.fullMonodromyLie_of_loops (smooth _) _ R.repr.1 ⊤
  intro a _
  obtain ⟨b,rfl⟩ := ClosedFamily.onto_classical a
  obtain ⟨c,hc,_⟩ := D.before_key R.α.symm b
  refine ⟨ClosedFamily.onClassical (D.X y).w c,?_⟩
  rw [Variation.loopChange_left (A := ClosedFamily.plane _) R.W,Variation.loopChange_left (A := ClosedFamily.plane _) E.moving.variation]
  exact (R.repr.2.2.2 c).trans hc

def Arrival.incl (a : (D.X y).G) : L.H :=
  ⟨before R.arc (D.vertical y a),by
    obtain ⟨b,_,he⟩ := D.before_key R.α a
    rw [Arrival.arc,he]
    exact (L.incl b).property⟩

theorem Arrival.act_incl (a : (D.X y).G) :
    L.act (R.incl L a) = R.W.loopMatrices (classicalLine _) (D.X y).w a := by
  obtain ⟨b,hb,he⟩ := D.before_key R.α a
  have ht : R.incl L a = L.incl b := Subtype.ext he
  rw [ht,L.act_incl]
  exact hb.trans (R.repr.2.2.2 a).symm

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
