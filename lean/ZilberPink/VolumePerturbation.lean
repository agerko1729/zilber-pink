import ZilberPink.VolumeAction
import ZilberPink.VolumeTangentComparison

/-!
# A one-sided perturbation bound on a shift band gives tangent agreement
-/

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
