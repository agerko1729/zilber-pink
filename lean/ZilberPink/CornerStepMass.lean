import ZilberPink.CornerStepBlocks
import ZilberPink.MovingTestJump

/-! # The sum of monodromy weights on a filtered subspace -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filtered Module JointCusp.Corner
variable {r : ℕ} {N M : Mat r} (D : Chains N) (E : Chains M) {U V : Submodule ℂ (Vec r)}

noncomputable def mass (U : Submodule ℂ (Vec r)) := ∑ j ∈ D.weights, j * D.jump U j

theorem level_outside {j : ℤ} (hj : j ∉ D.weights) : D.level j = D.level (j-1) := by
  refine le_antisymm (fun _ hv => (D.mem_level ..).mpr fun s hs => ?_) (D.level_mono (by omega))
  have he : D.grade s ≠ j := fun h => hj (h ▸ D.grade_mem s)
  exact (D.mem_level ..).mp hv s (by omega)

theorem mass_sum {s : Finset ℤ} (hs : D.weights ⊆ s) : D.mass U = ∑ j ∈ s, j * D.jump U j := by
  apply Finset.sum_subset hs
  intro j _ hj
  rw [jump,D.level_outside hj,sub_self,mul_zero]

theorem mass_congr (he : ∀ j, D.jump U j = E.jump V j) : D.mass U = E.mass V := by
  rw [D.mass_sum (s := D.weights ∪ E.weights) Finset.subset_union_left,
    E.mass_sum (s := D.weights ∪ E.weights) Finset.subset_union_right]
  simp only [he]

variable {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → ℤ} (h : AdaptedBasis b D.level m)
include h

theorem adapted_grade_mem (i : Fin r) : m i ∈ D.weights := by
  by_contra hn
  have hc := h.column i
  rw [D.level_outside hn] at hc
  have he := (h _ _).mp hc i (by omega)
  simp [Basis.coord_apply] at he

theorem block_jump (s : Finset (Fin r)) (j : ℤ) :
    D.jump (block b s) j = ∑ i ∈ s, if m i = j then (1:ℤ) else 0 := by
  unfold jump
  rw [block_inter _ _ h,block_inter _ _ h,block_rank,block_rank,← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

theorem block_mass (s : Finset (Fin r)) : D.mass (block b s) = ∑ i ∈ s, m i := by
  simp only [mass,D.block_jump h,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [D.adapted_grade_mem h i]

end ZilberPink.Coordinates.WeightEstimate.Chains
