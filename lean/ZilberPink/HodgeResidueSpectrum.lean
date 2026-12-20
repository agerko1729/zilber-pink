import ZilberPink.HodgeResidueData

/-! The eigenvalues of the logarithmic residue are rational numbers in the unit interval [0,1). -/

namespace ZilberPink.Coordinates.HodgeMinors.Residue

open Matrix

variable {d : ℕ} {T : Mat d}

def Normalized (L : Mat d) : Prop :=
  ∀ (v : Vec d) (c : ℂ), v ≠ 0 → L.mulVec v = c • v →
    ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ c = turn * (a:ℂ)

private theorem nil_eigen {A : Mat d} (h : IsNilpotent A) {v : Vec d} {c : ℂ}
    (hv : v ≠ 0) (he : A.mulVec v = c • v) : c = 0 := by
  have hp (n : ℕ) : (A^n).mulVec v = c^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]
  obtain ⟨n,hn⟩ := h
  by_contra hc
  exact smul_ne_zero (pow_ne_zero _ hc) hv ((hp n).symm.trans (by rw [hn,zero_mulVec]))

variable (D : Data T)

theorem Data.eigenvalue {v : Vec d} {c : ℂ} (hv : v ≠ 0) (he : D.L.mulVec v = c • v) :
    ∃ j : Fin D.m, c = D.eigen j := by
  have hex : ∃ j : Fin D.m, (projection D.S j).mulVec v ≠ 0 := by
    by_contra! h
    apply hv
    rw [← one_mulVec v,← sum_projection D.S D.pos,sum_mulVec]
    simp only [h,Finset.sum_const_zero]
  obtain ⟨j,hj⟩ := hex
  let u := (projection D.S j).mulVec v
  have hu : D.L.mulVec u = c • u := by
    unfold u
    rw [mulVec_mulVec,(D.commute_L j).eq,← mulVec_mulVec,he,mulVec_smul]
  have hp : D.part.mulVec u = D.eigen j • u := by
    unfold u
    rw [mulVec_mulVec,D.part_mul,smul_mulVec]
  have hz : D.N.mulVec u = ((D.m:ℂ)*(c-D.eigen j)) • u := by
    rw [Data.L,add_mulVec,hp,smul_mulVec] at hu
    rw [mul_smul,sub_smul,← hu,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ D.m_ne,one_smul]
  exact ⟨j,sub_eq_zero.mp ((mul_eq_zero.mp (nil_eigen D.nilp hj hz)).resolve_left D.m_ne)⟩

theorem Data.normalized : Normalized D.L := by
  intro v c hv he
  obtain ⟨j,rfl⟩ := D.eigenvalue hv he
  refine ⟨(j.val:ℚ) / D.m,by positivity,(div_lt_one (Nat.cast_pos.mpr D.pos)).mpr (Nat.cast_lt.mpr j.isLt),?_⟩
  unfold Data.eigen
  push_cast
  ring

end ZilberPink.Coordinates.HodgeMinors.Residue
