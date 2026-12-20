import ZilberPink.BKUMarkedBands
import ZilberPink.BKURelativeDescent
import ZilberPink.BKUPathJets

/-!
# Arithmetic descent from two bounded vectors and jets on the strict defect locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}
  {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z}

/-- Use the same paths for the height test and for boundary samples.
Only strict defect drops on this input enter the first two tests. -/
def RelativeBands (V : Variation (obj p hp).M r) (γ : PathChoice z) (Y : Subvariety (obj p hp).X) : Prop :=
  MarkedBands V γ (V.strictDefectLocus Y) ∧ V.RelativeJetPatches Y ∧ ChosenEscapeTest V γ (Y : Set _)

theorem ControlledPaths.finite_descent_of_bands (hγ : ControlledPaths V γ)
    (ha : ArithmeticProjection.Algebraic p) (hw : V.weight = 0) {Y : Subvariety (obj p hp).X}
    (hY : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set _)) (h : RelativeBands V γ Y) :
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics (obj p hp).M.chow (Z : Set _)) (Y : Set _) := by
  have hh := (hγ.shortPointBits_iff_bands ha hw _).mpr h.1
  exact ModelObj.finite_descent_of_relative_jets (stable p ha hp) hY h.2.1
    (hh.witnesses hw (obj p hp).smooth) (hγ.motionEscapeTest ha h.2.2)

theorem ControlledPaths.relativeBands (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hw : V.weight = 0) {Y : Subvariety (obj p hp).X} (hY : Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set _))
    (hh : V.ShortPointBits ((Y : Set _) ∩ {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole (obj p hp).X)}))
    (hj : V.HasDropJetPatches (Y : Set _)) (he : (obj p hp).MotionEscapeTest V (Y : Set _)) :
    RelativeBands V γ Y := by
  have ht := (hh.witnesses hw (obj p hp).smooth).of_orbit_drop (stable p ha hp) hY
  refine ⟨?_,hj.relative,(hγ.motionEscapeTest_iff ha hY ht).mp he⟩
  intro k
  filter_upwards [(hγ.shortPointBits_iff_bands ha hw _).mp hh k] with L hL x hx hb
  exact hL x (V.strictDefectLocus_subset Y hx) hb

end AffinePrincipal

end
end ZilberPink.Coordinates
