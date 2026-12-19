import ZilberPink.CharacterCompletedCount
import ZilberPink.CharacterDyadicReduction
import ZilberPink.CharacterFiniteReduction

/-!
# The exact index of a reduced character in a family of punctured planes
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic Trace PathCover
namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q)
    (x : B) (hn : (D.X x).P.Nonempty) (ρ : (D.X x).G →* Matrix (Fin r) (Fin r) ℤ)

def matrixLabel : (D.sheets ℤ).Total := ⟨x,fun a => (ρ a).trace⟩

theorem finite_matrixLabel_iff :
    ((D.sheets ℤ).reached (D.matrixLabel x ρ) x).Finite ↔
      (traceOrbit ((D.splitExact x).completed (Plane.fg hn)).conjugation (dyadicCharacter ρ)).Finite :=
  (D.completed_finite_iff x (t := fun a => (ρ a).trace) ⟨ρ,fun _ => rfl⟩ hn
    (dyadicCharacter_continuous ρ) Int.cast_injective (dyadicCharacter_eta ρ)).symm

variable [LocPathConnectedSpace B]

theorem reduced_index (m : ℕ) (hq : 0 < q) :
    (D.stabilizer (D.reduced m (D.matrixLabel x ρ))).index =
      (traceOrbit ((D.splitExact x).completed (Plane.fg hn)).conjugation (residueTrace ρ m)).ncard := by
  let t := fun a => ((ρ a).trace : ZMod (2^m))
  have h : TraceOver (D.X x) r t :=
    TraceOver.map (Int.castRingHom (ZMod (2^m))) (χ := fun a => (ρ a).trace) ⟨ρ,fun _ => rfl⟩
  let c : (D.sheets (ZMod (2^m))).Total := ⟨x,t⟩
  change (D.stabilizer c).index = _
  rw [D.index_eq_card]
  exact (D.completed_count x h hn (residueTrace_continuous ρ m) injective_id
    (residueTrace_eta ρ m) (D.finite_reached c hq h x)).symm

end Family
end
end ZilberPink.Energy.Characters
