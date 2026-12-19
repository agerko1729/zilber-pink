import ZilberPink.VolumeLawsComplete
import ZilberPink.VolumeStrict

/-!
# Action of a volume-preserving symmetry up to an additive constant
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

/-- The constant giving the change in normalized volume is allowed
    to be nonzero. It drops out of the threshold gains. -/
structure Action where
  map : X ≃o X
  offset : ℝ
  volume : ∀ a, V.v (map a) = V.v a + offset
  shift : ∀ a s, map (V.sh s a) = V.sh s (map a)

namespace Action

variable {V} (F : V.Action)

theorem threshold (a b : X) (s : ℝ) : V.F (F.map a) (F.map b) s = V.F a b s := by
  unfold Volume.F gain
  rw [← F.shift,← F.map.map_sup,F.volume,F.volume]
  ring

theorem law (a b : X) : V.law (F.map a) (F.map b) = V.law a b :=
  Law.ext_test fun s => by rw [V.test,V.test,F.threshold]

theorem square (a b : X) : V.E (F.map a) (F.map b) = V.E a b := by
  rw [← V.second,← V.second,F.law]

theorem isometry :
    letI := V.metric
    Isometry F.map := by
  letI := V.metric
  apply Isometry.of_dist_eq
  intro a b
  change Real.sqrt _ = Real.sqrt _
  rw [F.square]

end Action

end Volume

end
end ZilberPink.Transport
