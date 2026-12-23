import ZilberPink.VolumeLawsComplete
import ZilberPink.VolumeLawTriangle
import ZilberPink.RelativeLawNoLoss
import ZilberPink.VolumeTangentComparison

/-!
# A one-sided perturbation bound on a shift band gives tangent agreement
-/

/-!
## Exact separation by the two directed volume gaps
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

theorem zero_of_gain {x y : X} (h : V.gain x y = 0) : V.U x y 0 = 0 := by
  have hF : V.F x y 0 = 0 := by rw [F,V.zero,h]
  obtain ⟨r,hr,h₀⟩ := ((V.U_large x y).and (eventually_ge_atTop 0)).exists
  have hu := V.U_step x y h₀
  rw [hr,hF,mul_zero,sub_zero] at hu
  exact le_antisymm hu (V.U_nonneg x y 0)

theorem E_eq_zero_of_le {x y : X} (h : x ≤ y) (he : V.v y ≤ V.v x) : V.E x y = 0 := by
  have hu : V.gain x y = 0 := by rw [gain,sup_eq_right.mpr h,(V.mono h).antisymm he,sub_self]
  have hv : V.gain y x = 0 := by rw [gain,sup_eq_left.mpr h,sub_self]
  rw [E,V.zero_of_gain hu,V.zero_of_gain hv,zero_add]

theorem dist_zero_iff (x y : X) : V.E x y = 0 ↔ V.gain x y = 0 ∧ V.gain y x = 0 := by
  constructor
  · intro h
    have ht := (V.law x y).first_moment_le_norm
    rw [V.second,h,Real.sqrt_zero,V.firstAbove] at ht
    have hx := V.F_nonneg x y 0
    have hy := V.F_nonneg y x 0
    simp only [F,V.zero] at ht hx hy
    constructor <;> linarith only [ht,hx,hy]
  rintro ⟨hu,hv⟩
  rw [E,V.zero_of_gain hu,V.zero_of_gain hv,zero_add]

end Volume

end
end ZilberPink.Transport

/-!
## Action of a volume-preserving symmetry up to an additive constant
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

/-! ## Tangent agreement -/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type} [Lattice X] (V : Volume X)

open UniformSpace Trace.Rectangle
variable (F G : V.Action) (a : X)

/-- A sufficient order estimate for the action of a small matrix difference.
    The ideal action fixes the origin. The bound on the volume change
    covers in particular two actions of determinant of modulus one. -/
def SmallDifference : Prop :=
  G.map a = a ∧ G.offset ≤ F.offset ∧ ∃ r : ℝ, 0 < r ∧
    ∀ x ≤ V.sh r a, F.map x ≤ G.map x ⊔ V.sh (-r) a

theorem smallDifference_gatePair (h : V.SmallDifference F G a) :
    letI := V.metric
    V.GatePair (u := ((↑) : X → Completion X)) a (Completion.map F.map) (Completion.map G.map) := by
  letI := V.metric
  obtain ⟨ha,hg,r,hr,he⟩ := h
  have hf := F.isometry
  have hg' := G.isometry
  refine ⟨hf.completion_map,hg'.completion_map,?_,r,hr,?_⟩
  · rw [Completion.map_coe hg'.uniformContinuous,ha]
  intro x hx
  rw [Completion.map_coe hf.uniformContinuous,Completion.map_coe hg'.uniformContinuous]
  have ht := G.map.monotone hx.1
  rw [G.shift,ha] at ht
  have hp : F.map x ≤ G.map x := (he x hx.2).trans (sup_le le_rfl ht)
  have hq : V.v (G.map x) ≤ V.v (F.map x) := by rw [F.volume,G.volume]; linarith only [hg]
  apply eq_of_dist_eq_zero
  rw [Completion.dist_eq]
  change Real.sqrt (V.E (F.map x) (G.map x)) = 0
  rw [V.E_eq_zero_of_le hp hq,Real.sqrt_zero]

end Volume

end
end ZilberPink.Transport
