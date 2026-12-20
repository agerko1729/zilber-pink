import ZilberPink.LowFamilyWhole
import ZilberPink.CharacterAction

/-!
# Finite geometric trace orbit for full monodromy at nonexceptional parameters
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

variable {V : Variation (model (D.X x).P) r}

def hodgeSheet (x : B) (V : Variation (model (D.X x).P) r) : (D.sheets (Mat r)).Total :=
  ⟨x,V.loopMatrices (classicalLine _) (D.X x).w⟩

def hodgeTrace (x : B) (V : Variation (model (D.X x).P) r) : (D.X x).G → ℤ :=
  readTrace ∘ V.loopMatrices (classicalLine _) (D.X x).w

def FiniteHodgeOrbit (x : B) (V : Variation (model (D.X x).P) r) : Prop :=
  (Arithmetic.traceOrbit (D.action x) (D.hodgeTrace x V)).Finite

theorem hodge_index [LocPathConnectedSpace B] : D.FiniteHodgeOrbit x V ↔
    (D.stabilizer (D.mapRaw readTrace (D.hodgeSheet x V))).FiniteIndex := by
  change (Arithmetic.traceOrbit (D.action x) (D.hodgeTrace x V)).Finite ↔
    (D.stabilizer (⟨x,D.hodgeTrace x V⟩ : (D.sheets ℤ).Total)).FiniteIndex
  rw [Subgroup.finiteIndex_iff,D.index_eq_orbit]
  exact ⟨fun h => ((ncard_pos h).mpr ⟨_,mem_range_self 1⟩).ne',
    fun h => finite_of_ncard_ne_zero h⟩

theorem hodge_anchor {z : Space (D.X x).P} (h : V.FullMonodromyLie (smooth _) z) :
    ∃ L, Polarized V.weight V.label (form V (D.X x).w) L ∧
      D.hodgeSheet x V ∈ D.supported V.weight V.label (form V (D.X x).w) L := by
  let t := ClosedFamily.mark (D.X x).w
  exact ⟨V.H t t,V.polarized _ _ (V.covers _),⟨V,rfl,rfl,rfl,fun _ => rfl⟩,weil_mem_loop_span h _⟩

theorem finite_hodge_full [LocPathConnectedSpace B] (hm : D.stationary) (hx : D.arithmeticMark)
    (ha : D.regularPoles) (E : Patch (fun z => (D.X z).P) x k n l) (he : E.D.g E.b ∉ lowTuples n k)
    {z : Space (D.X x).P} (hv : V.FullMonodromyLie (smooth _) z) : D.FiniteHodgeOrbit x V := by
  obtain ⟨L,hL,hb⟩ := D.hodge_anchor hv
  exact D.hodge_index.mpr (D.finite_trace_off_low hm hx ha hL hb E he)

end Family
end
end ZilberPink.Energy.Characters
