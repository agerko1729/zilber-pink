import ZilberPink.LowFamilyClosed
import ZilberPink.LowFamilyClopen
import ZilberPink.LowFamilyTraces

/-!
# Geometric finiteness on interior components of marked Hodge realizations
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

def regularPoles := Atlas (fun z => (D.X z).P)

def arithmeticMark := ∀ x, IsAlgebraic ℚ (D.X x).w.val

theorem marked_supported (hm : D.stationary) (hx : D.arithmeticMark) :
    LocallyMarked (fun c => (D.X c.proj).P) (D.supported w a Q L) := by
  intro c hc
  obtain ⟨V,hv⟩ := hc.1
  obtain ⟨S,hs,hg⟩ := exists_generating_loops (D.X c.proj).P (D.X c.proj).w
  exact ⟨r,V,_,S,hx _,hs,D.near_supported hm hc hs hg hv⟩

theorem interior_supported (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) (hL : Polarized w a Q L) : IsClopen (interior (D.supported w a Q L)) :=
  (D.marked_supported hm hx).clopen_interior
    (Atlas.lift ha (D.sheets (Mat r)).covering.isLocalHomeomorph) (D.closed_supported hm hL)

/-- The conclusion uses all loops of the base. No arithmetic
finite-orbit assertion is an input. -/
theorem finite_trace_of_interior [LocPathConnectedSpace B] (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) (hL : Polarized w a Q L) (hb : b ∈ interior (D.supported w a Q L)) :
    (D.stabilizer (D.mapRaw readTrace b)).FiniteIndex := by
  have hi := D.interior_supported hm hx ha hL
  apply D.finite_trace_of_possible (w := w) (a := a) (Q := Q)
  rintro c ⟨p⟩
  have ht := (isPreconnected_range p.continuous).subset_isClopen hi ⟨b,⟨0,p.source⟩,hb⟩ ⟨1,p.target⟩
  exact (interior_subset ht).1

theorem finite_trace_off_low [LocPathConnectedSpace B] (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) (hL : Polarized w a Q L) (hb : b ∈ D.supported w a Q L)
    (E : Patch (fun z => (D.X z).P) b.proj k n l) (he : E.D.g E.b ∉ lowTuples n k) :
    (D.stabilizer (D.mapRaw readTrace b)).FiniteIndex := by
  obtain ⟨F,hF,_⟩ := E.lift (D.sheets (Mat r)).covering.isLocalHomeomorph (y := b) rfl
  exact D.finite_trace_of_interior hm hx ha hL
    (F.interior_of_nonexceptional (D.marked_supported hm hx) hb (hF.symm ▸ he))

end Family
end
end ZilberPink.Energy.Characters
