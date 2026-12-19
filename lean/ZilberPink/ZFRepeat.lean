import ZilberPink.FFAxes
import ZilberPink.MRSpan

/-!
# At a repeated Hodge structure the summands have no independent directions
-/

namespace ZilberPink.Coordinates.HodgeSum

open MatrixWords Set

variable {r : ℕ}

theorem equal_projections {w : ℤ} {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0)
    {T : Mat (r+r)} (hT : T ∈ lie (pointGroup w (Fin.append a a) (block B B))) :
    (projLeft r r).l T = (projRight r r).l T := by
  let S := range fun A : Mat r => block A A
  have hG : RationalGroup (frameClosure S) := by
    refine RegularHom.rational_closure ⟨1, block_one⟩ ?_ ?_
    · rintro _ ⟨A, rfl⟩ _ ⟨C, rfl⟩
      exact ⟨A * C, (block_mul A A C C).symm⟩
    rintro σ _ ⟨A, rfl⟩
    exact ⟨A.map σ, (block_map A A σ.toRingHom).symm⟩
  have hbb : (block B B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero hB hB
  have hg : pointGroup w (Fin.append a a) (block B B) ⊆ frameClosure S := by
    apply pointGroup_le _ _ _ hG
    intro A hA
    refine ⟨torus_invertible _ _ _ hbb hA, subset_affine S ?_⟩
    obtain ⟨t, _, he⟩ := hA
    rw [(torusOperator_iff _ _ _ hbb t A).mpr he, torus_block _ _ _ hB hB]
    exact mem_range_self _
  have ht : T ∈ Submodule.span ℂ S := lie_subset_submodule (fun _ h => affine_mem_span (hg h).2) hT
  have hh : Submodule.span ℂ S ≤ ((projLeft r r).l - (projRight r r).l).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, rfl⟩
    exact sub_eq_zero.mpr (((projLeft r r).l_eq (project_left A A)).trans
      ((projRight r r).l_eq (project_right A A)).symm)
  exact sub_eq_zero.mp (hh ht)

end ZilberPink.Coordinates.HodgeSum
