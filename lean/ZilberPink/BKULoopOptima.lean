import ZilberPink.RationalPowerTraces

/-!
# Testing optima on a realization with prescribed loop matrices
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable {V} {s : ℕ} {W : Variation B.M s} {z : B.X} {F : Mat s →ₗ[ℂ] Mat r}

/-- Even if the larger system is not full, its optima contain those
of the full target. No assertion about the filtration of the larger
system being uniquely determined by its loops is used. -/
theorem LoopMap.optima_subset_of_full (h : W.LoopMap V z F) (hw : W.weight = V.weight)
    (hv : V.FullMonodromyLie B.smooth z) (A : Set (Subvariety B.X)) :
    optima V.data.e A ⊆ optima W.data.e A := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  have he : D.moving.variation.data.e = V.data.e :=
    funext fun Y => congrArg (· - sdim Y) (congrFun (hv.moving_orbit D) Y)
  rw [← he]
  exact (h.moving_representation hw D).optima_subset B.smooth A

end Variation

end
end ZilberPink.Coordinates
