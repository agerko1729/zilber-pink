import ZilberPink.MovingTestJump
import ZilberPink.ACZLead

/-! # Comparison of opposite weights by the power of the logarithm -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module Set

noncomputable section

variable {r : ℕ} {N L : Mat r} (D : Chains N) {a : Fin r → ℤ}

private theorem powers_lower (m : ℕ) (k : ℤ) {v : Vec r} (hv : v ∈ D.level k) :
    (N^m).mulVec v ∈ D.level (k-2*m) := by
  induction m with
  | zero => simpa only [pow_zero,one_mulVec,Nat.cast_zero,mul_zero,sub_zero] using hv
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,show k-2*(↑(m+1):ℤ) = k-2*m-2 by omega]
    exact D.lowers_level _ ih

private theorem filtration_lower (hl : ∀ j, MapsTo N.mulVec (step a L j) (step a L (j-1)))
    (m : ℕ) (p : ℤ) {v : Vec r} (hv : v ∈ step a L p) :
    (N^m).mulVec v ∈ step a L (p-m) := by
  induction m with
  | zero => simpa only [pow_zero,one_mulVec,Nat.cast_zero,sub_zero] using hv
  | succ m ih =>
    rw [pow_succ',← mulVec_mulVec,show p-(↑(m+1):ℤ) = p-m-1 by omega]
    exact hl _ ih

private theorem middle_coord (m : ℕ) (v : Vec r) (s : D.Index) (hs : D.grade s = m)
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

theorem horizontal_jump (hl : ∀ j, MapsTo N.mulVec (step a L j) (step a L (j-1))) (p : ℤ) (m : ℕ) :
    D.jump (stepSpace a L p) m ≤ D.jump (stepSpace a L (p-m)) (-(m:ℤ)) := by
  let U := stepSpace a L p
  let W := U ⊓ D.level (m:ℤ)
  let A := (D.project (-(m:ℤ))).mulVecLin.comp (N^m).mulVecLin
  have he : W ⊓ A.ker = U ⊓ D.level ((m:ℤ)-1) := by
    apply le_antisymm
    · rintro v ⟨⟨hu,hv⟩,hz⟩
      refine ⟨hu,(D.mem_level _ _).mpr fun s hs => ?_⟩
      rcases (show (m:ℤ) ≤ D.grade s by omega).eq_or_lt with hh|hh
      · exact D.middle_coord m v s hh.symm hz
      exact (D.mem_level _ _).mp hv s hh
    rintro v ⟨hu,hv⟩
    refine ⟨⟨hu,D.level_mono (by omega) hv⟩,?_⟩
    exact D.project_above ((D.mem_level _ _).mp (D.powers_lower m _ hv)) (by omega)
  have hi : W.map A ≤ D.gradedSpace (stepSpace a L (p-m)) (-(m:ℤ)) := by
    rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨(N^m).mulVec x,⟨filtration_lower hl m p hx,D.level_mono (by omega) (D.powers_lower m _ hy)⟩,rfl⟩
  have h := Submodule.finrank_mono hi
  have hd := Filtered.map_add_kernel A W
  rw [he] at hd
  rw [D.jump_eq _ (-(m:ℤ))]
  change (finrank ℂ W:ℤ) - finrank ℂ ↥(U ⊓ D.level ((m:ℤ)-1)) ≤ _
  rw [← hd,Nat.cast_add,add_sub_cancel_right]
  exact Int.ofNat_le.mpr h

end
end ZilberPink.Coordinates.WeightEstimate.Chains
