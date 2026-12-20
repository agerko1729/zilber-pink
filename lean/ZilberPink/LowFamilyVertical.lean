import ZilberPink.LowFamilyMoving
import ZilberPink.CharacterTotalOrbit
import ZilberPink.SpreadIsometry

/-!
# The rational vertical representation on the kernel of the projection from the tube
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

abbrev verticalGroup := (D.projLoops x).ker

def integralFiber : (D.X x).G →* Square ℤ r :=
  (V.integerPiMatrices (ClosedFamily.mark (D.X x).w)).comp (ClosedFamily.onClassical (D.X x).w)

def rationalFiber : (D.X x).G →* Square ℚ r :=
  (Int.castRingHom ℚ).mapMatrix.toMonoidHom.comp (D.integralFiber x V)

def rationalVertical : D.verticalGroup x →* Square ℚ r :=
  (D.rationalFiber x V).comp (D.splitExact x).kernelEquiv.symm.toMonoidHom

theorem hodgeTrace_fiber (a : (D.X x).G) : D.hodgeTrace x V a = (D.integralFiber x V a).trace := by
  apply readTrace_eq
  have h := ClosedFamily.cast_classical V a
  change (D.integralFiber x V a).map (Int.castRingHom ℂ) = _ at h
  rw [← h,← AddMonoidHom.map_trace]
  rfl

theorem hodgeTrace_rational (a : (D.X x).G) : matrixTrace (D.rationalFiber x V) a = D.hodgeTrace x V a := by
  rw [D.hodgeTrace_fiber]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).symm

theorem vertical_range : range (D.rationalVertical x V) =
    range (fun g => (V.integerPiMatrices (ClosedFamily.mark (D.X x).w) g).map (Int.castRingHom ℚ)) := by
  let f := fun g => (V.integerPiMatrices (ClosedFamily.mark (D.X x).w) g).map (Int.castRingHom ℚ)
  exact (ClosedFamily.onto_classical.comp (D.splitExact x).kernelEquiv.symm.surjective).range_comp f

theorem finite_iff_vertical :
    D.FiniteHodgeOrbit x V ↔ (traceOrbit (conj (D.verticalGroup x)) (matrixTrace (D.rationalVertical x V))).Finite := by
  let χ := matrixTrace (D.rationalFiber x V)
  have h : TraceOver (D.X x) r χ := ⟨D.rationalFiber x V,fun _ => rfl⟩
  have he : (traceOrbit (D.action x) χ).Finite ↔ D.FiniteHodgeOrbit x V :=
    OrdinaryTrace.restrict_iff id (fun z : ℤ => (z:ℚ)) Int.cast_injective
      (fun _ _ => D.hodgeTrace_rational x V _) (fun _ _ _ _ h => h)
  rw [← he,← D.reached_action,D.reached_total _ h]
  exact ((D.splitExact x).traceOrbit_kernel χ).symm

end Family
end
end ZilberPink.Energy.Characters
