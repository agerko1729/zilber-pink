import ZilberPink.TubePathReading

/-!
# Every lifted path admits a polarized reading when the initial marking persists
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

/-- The initial moving system is supported throughout a neighborhood on its sheet. -/
def Persistent : Prop := D.stationary ∧ D.arithmeticMark ∧ D.regularPoles ∧ Supported (E := E)

theorem Persistent.arrival (m : Persistent (E := E)) (χ : (D.X y).G → Mat E.s)
    (α : D.Across (E.moving.variation.loopMatrices (classicalLine _) (D.X x).w : _ → _) χ) :
    ∃ W, D.represents ⟨y,χ⟩ 0 E.moving.variation.label (form (E := E)) W :=
  show (⟨y,χ⟩ : (D.sheets (Mat E.s)).Total) ∈ D.possible 0 E.moving.variation.label (form (E := E)) from
    interior_subset (D.propagated m.1 m.2.1 m.2.2.1 m.2.2.2 ⟨α⟩)

abbrev Cover := PathCover.Total (D.mark x)

def Arrival.endpoint (g : L.H) (θ : Path (D.X y).w z) : Cover (D := D) (x := x) :=
  ⟨D.inclusion y z,R.travel L g θ⟩

def records (u : Cover (D := D) (x := x)) (C : Mat E.s) : Prop :=
  ∃ (y : B) (R : Arrival (E := E) y) (g : L.H) (z : punctured (D.X y).P)
    (θ : Path (D.X y).w z), R.endpoint L g θ = u ∧ R.output L g θ = C

theorem records_all (m : Persistent (E := E)) (u : Cover (D := D) (x := x)) : ∃ C, L.records u C := by
  obtain ⟨⟨⟨y,z⟩,hz⟩,p⟩ := u
  letI := pathConnected_punctured (D.X y).P
  let θ := PathConnectedSpace.somePath (D.X y).w ⟨z,hz⟩
  obtain ⟨χ,α,g,h⟩ := D.factors (D.hodgeSheet x E.moving.variation).label θ p
  obtain ⟨W,hW⟩ := m.arrival χ α
  let R : Arrival (E := E) y := ⟨χ,α,W,hW⟩
  let k : L.H := ⟨g.val,L.contains g.property⟩
  exact ⟨R.output L k θ,y,R,k,_,θ,congrArg (PathCover.Total.mk _) h,rfl⟩

def frame (m : Persistent (E := E)) (u : Cover (D := D) (x := x)) := (L.records_all m u).choose

theorem frame_records (m : Persistent (E := E)) (u : Cover (D := D) (x := x)) : L.records u (L.frame m u) :=
  (L.records_all m u).choose_spec

theorem frame_polarized (m : Persistent (E := E)) (u : Cover (D := D) (x := x)) :
    Polarized 0 E.moving.variation.label (form (E := E)) (L.frame m u) := by
  obtain ⟨_,R,g,_,θ,_,he⟩ := L.frame_records m u
  rw [← he]
  exact R.polarized L g θ

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
