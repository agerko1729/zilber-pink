import ZilberPink.DivisorGeometryCube

/-!
# Unit polydisks with a specified set of deleted coordinate hyperplanes
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

def corners (I : Set (Fin n)) := {t : Vec n | ∀ i ∈ I, t i ≠ 0}

def box (I : Set (Fin n)) := Metric.ball 0 1 ∩ corners I

variable (I : Set (Fin n))

theorem open_corners : IsOpen (corners I) := by
  have he : corners I = ⋂ i : I, {t : Vec n | t i.val ≠ 0} := by
    ext t
    simp [corners]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i.val) continuous_const

theorem open_box : IsOpen (box I) := Metric.isOpen_ball.inter (open_corners I)

theorem region_subset_box : PuncturedCube.region n ⊆ box I := fun _ h =>
  ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (h i).2),fun i _ => (h i).1⟩

end ArcResolution
end
end ZilberPink.Coordinates
