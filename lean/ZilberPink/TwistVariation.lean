import ZilberPink.TwistHorizontal
import ZilberPink.TwistMatrix
import ZilberPink.TwistPolarization
import ZilberPink.TransportChart
import ZilberPink.SmoothCover

/-!
# A polarizable integral variation of weight zero

The even-weight components of the tensor representation, twisted
degree by degree, form a variation on the original base. The flat
patches are unchanged. The lattice and pairing are given by the
same polynomial over ℤ and ℚ respectively.
-/

namespace ZilberPink.Coordinates.Variation

open Twist
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) (m k : ℕ)

/-- Form the direct sum of the Tate-twisted even-weight components. -/
noncomputable def tensorVariation : Variation M (size r m k V.weight) where
  weight := 0
  label := tag m k V.weight V.label
  patch := V.patch
  covers := V.covers
  openPatch := V.openPatch
  change i j x := liftRep m k V.weight (V.change i j x)
  id_change i x hi := by
    rw [V.id_change _ _ hi, liftRep_one _ _ _ (Int.castRingHom ℂ) Int.cast_injective]
  cocycle i j l x hi hj hl := by
    rw [← liftRep_mul _ _ _ (Int.castRingHom ℂ) Int.cast_injective, V.cocycle i j l x hi hj hl]
  locallyConstant i j x hi hj :=
    (V.locallyConstant i j x hi hj).mono (fun _ h => congrArg (liftRep m k V.weight) h)
  Q i := liftRep m k V.weight (V.Q i)
  H i x := rep m k V.weight (V.H i x)
  polarized i x hi :=
    Twist.polarized m k (V.polarized i x hi) (map_liftRep m k V.weight (algebraMap ℚ ℂ) (V.Q i))
  isometry i j x hi hj v u := by
    dsimp only
    rw [map_liftRep]
    exact rep_isometry m k V.weight (V.isometry i j x hi hj) v u
  compatibility i j x hi hj p := by
    let e := V.transition hi hj
    have hA : e.l.det ≠ 0 := by
      intro hz
      have h := congrArg Matrix.det e.lv
      simp [Matrix.det_mul, hz] at h
    rw [map_liftRep]
    exact map_piece m k V.weight (V.polarized j x hj).basis (V.polarized i x hi).basis hA
      (V.compatibility i j x hi hj) p
  transversality i d f hf hp := by
    obtain ⟨S, hS⟩ := V.transversality i d f hf hp
    exact ⟨_, horizontalFrame m k V.weight hS (hp.mono (fun _ h => (V.polarized i _ h).basis))⟩

@[simp] theorem tensorVariation_weight : (V.tensorVariation m k).weight = 0 := rfl

end ZilberPink.Coordinates.Variation
