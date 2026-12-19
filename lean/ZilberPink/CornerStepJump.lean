import ZilberPink.MixedCuspPowers
import ZilberPink.MovingTestHorizontal

/-!
# The middle power of a Jordan string on filtered subspaces

The dimension comparison here generalizes `MovingTestHorizontal`
to arbitrary pairs of subspaces.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module Set
noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N)

private theorem string_coord (m : ℕ) (v : Vec r) (s : D.Index) (hs : D.grade s = m)
    (he : (D.project (-(m:ℤ))).mulVec ((N^m).mulVec v) = 0) : D.B.coord s v = 0 := by
  rcases s with ⟨i,j⟩
  change (D.l i:ℤ) - 2*j.val = (m:ℤ) at hs
  let b : Fin (D.l i+1) := ⟨j.val+m,by omega⟩
  have hb : D.grade ⟨i,b⟩ = -(m:ℤ) := by
    change (D.l i:ℤ) - 2*(↑(j.val+m):ℤ) = -(m:ℤ)
    omega
  have hh := congrArg (D.B.coord ⟨i,b⟩) he
  rw [D.project_coord,if_pos hb,map_zero,← D.dual_coord i b,mulVec_mulVec,← pow_add,
    show D.l i-b.val+m = D.l i-j.val by change D.l i-(j.val+m)+m = _; omega,D.dual_coord] at hh
  exact hh

theorem powers_jump (m : ℕ) {U V : Submodule ℂ (Vec r)} (hl : MapsTo (N^m).mulVec U V) :
    D.jump U m ≤ D.jump V (-(m:ℤ)) := by
  let W := U ⊓ D.level (m:ℤ)
  let A := (D.project (-(m:ℤ))).mulVecLin.comp (N^m).mulVecLin
  have he : W ⊓ A.ker = U ⊓ D.level ((m:ℤ)-1) := by
    apply le_antisymm
    · rintro v ⟨⟨hu,hv⟩,hz⟩
      refine ⟨hu,(D.mem_level _ _).mpr fun s hs => ?_⟩
      rcases (show (m:ℤ) ≤ D.grade s by omega).eq_or_lt with hh|hh
      · exact D.string_coord m v s hh.symm hz
      exact (D.mem_level _ _).mp hv s hh
    rintro v ⟨hu,hv⟩
    refine ⟨⟨hu,D.level_mono (by omega) hv⟩,?_⟩
    exact D.project_above ((D.mem_level _ _).mp (D.level_pow m hv)) (by omega)
  have hi : W.map A ≤ D.gradedSpace V (-(m:ℤ)) := by
    rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨(N^m).mulVec x,⟨hl hx,D.level_mono (by omega) (D.level_pow m hy)⟩,rfl⟩
  have h := Submodule.finrank_mono hi
  have hd := Filtered.map_add_kernel A W
  rw [he] at hd
  rw [D.jump_eq _ (-(m:ℤ))]
  change (finrank ℂ W:ℤ) - finrank ℂ ↥(U ⊓ D.level ((m:ℤ)-1)) ≤ _
  rw [← hd,Nat.cast_add,add_sub_cancel_right]
  exact Int.ofNat_le.mpr h

end
end ZilberPink.Coordinates.WeightEstimate.Chains
