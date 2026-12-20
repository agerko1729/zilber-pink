import ZilberPink.AdjointMotionPowers

/-! Every spectral value for conjugation is a ratio of diagonal values of the acting matrix. -/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates Module
noncomputable section

namespace Frame

variable {r : ℕ} {A : Mat r} (F : Frame A)

theorem eigen {t : ℂ} {y : Vec r} (hy : y ≠ 0) (he : A.mulVec y = t • y) : ∃ i, F.diag i = t := by
  classical
  let x := F.B⁻¹.mulVec y
  have hx : F.B.mulVec x = y := by
    rw [show x = F.B⁻¹.mulVec y from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr F.det),one_mulVec]
  have hh : (F.reduced 1).mulVec x = t • x := by
    rw [reduced,pow_one,←mulVec_mulVec,hx,←mulVec_mulVec,he,mulVec_smul]
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    have he' : x = 0 := funext fun i => Classical.byContradiction fun hi =>
      h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact hy (by rw [←hx,he',mulVec_zero])
  obtain ⟨i,hi,hm⟩ := s.exists_max_image F.level hs
  have hv : (F.reduced 1).mulVec x i = F.diag i * x i := by
    rw [mulVec,dotProduct,Finset.sum_eq_single i]
    · rw [F.reduced_entry 1 i i le_rfl,if_pos rfl,pow_one]
    · intro j _ hji
      by_cases hj : x j = 0
      · rw [hj,mul_zero]
      rw [F.reduced_entry 1 i j (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)),if_neg hji.symm,zero_mul]
    · simp
  exact ⟨i,mul_right_cancel₀ (Finset.mem_filter.mp hi).2 (hv.symm.trans (congrFun hh i))⟩

theorem ratio {X : Mat r} {t : ℂ} (hd : A.det ≠ 0) (hX : X ≠ 0) (he : A * X = t • (X * A)) :
    ∃ i j, F.diag j ≠ 0 ∧ F.diag i = t * F.diag j := by
  classical
  let s := Finset.univ.filter (fun i => X.mulVec (F.B.col i) ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    have he' (i) : X.mulVec (F.B.col i) = 0 := Classical.byContradiction fun hi =>
      h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have hh : X * F.B = 0 := Matrix.ext fun i j => congrFun (he' j) i
    exact hX (((isUnit_iff_isUnit_det F.B).mpr (isUnit_iff_ne_zero.mpr F.det)).mul_right_cancel (hh.trans (zero_mul _).symm))
  obtain ⟨j,hj,hm⟩ := s.exists_min_image F.level hs
  let y := X.mulVec (F.B.col j)
  have hy : y ≠ 0 := (Finset.mem_filter.mp hj).2
  have hv : X.mulVec (A.mulVec (F.B.col j)) = F.diag j • y := by
    rcases F.chain j with h|⟨l,hl,h⟩
    · rw [h,mulVec_smul]
    have hw : X.mulVec (F.B.col l) = 0 := Classical.byContradiction fun hn =>
      hl.not_ge (hm l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    rw [h,mulVec_add,mulVec_smul,hw,add_zero]
  have ha : A.mulVec y = (t * F.diag j) • y := by
    rw [show y = X.mulVec (F.B.col j) from rfl,mulVec_mulVec,he,smul_mulVec,←mulVec_mulVec,hv,smul_smul]
  obtain ⟨i,hi⟩ := F.eigen hy ha
  refine ⟨i,j,?_,hi⟩
  intro hz
  rw [hz,mul_zero,zero_smul] at ha
  have hh := congrArg A⁻¹.mulVec ha
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,mulVec_zero] at hh
  exact hy hh

end Frame

end
end ZilberPink.AdjointMotion
