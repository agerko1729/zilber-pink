import ZilberPink.CMMatrices

/-!
# Upper triangular representatives at fixed positive determinant

The left action of the integral special linear group has one
reduced upper triangular representative per orbit. Multiplication
on the right permutes these orbits.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section

abbrev Rep (N : ℕ) := ↥(FixedDetMatrices.reps (N : ℤ))

namespace Rep
variable {N : ℕ}

def mat (A : Rep N) : MatZ := A.val.val

theorem det (A : Rep N) : A.mat.det = N := A.val.property
theorem det_pos (A : Rep N) (hN : 0 < N) : 0 < A.mat.det := by rw [A.det]; exact_mod_cast hN
theorem low (A : Rep N) : A.mat 1 0 = 0 := A.property.1
theorem top_pos (A : Rep N) : 0 < A.mat 0 0 := A.property.2.1
theorem nonneg (A : Rep N) : 0 ≤ A.mat 0 1 := A.property.2.2.1
theorem diagonal (A : Rep N) : A.mat 0 0 * A.mat 1 1 = N := by
  simpa [Matrix.det_fin_two,A.low] using A.det
theorem bot_pos (A : Rep N) (hN : 0 < N) : 0 < A.mat 1 1 := by
  apply pos_of_mul_pos_right _ A.top_pos.le
  rw [A.diagonal]
  exact_mod_cast hN
theorem reduced (A : Rep N) (hN : 0 < N) : A.mat 0 1 < A.mat 1 1 := by
  have h : |A.mat 0 1| < |A.mat 1 1| := A.property.2.2.2
  rwa [abs_of_nonneg A.nonneg,abs_of_pos (A.bot_pos hN)] at h

theorem exists_of_det (hN : 0 < N) (A : MatZ) (hd : A.det = N) :
    ∃ (B : Rep N) (g : SL(2,ℤ)), A = (g : MatZ) * B.mat := by
  let C := fun B : FixedDetMatrix (Fin 2) ℤ (N : ℤ) =>
    ∃ (R : Rep N) (g : SL(2,ℤ)), B.val = (g : MatZ) * R.mat
  have hm (g : SL(2,ℤ)) (B) (h : C B) : C (g • B) := by
    obtain ⟨R,a,ha⟩ := h
    refine ⟨R,g*a,?_⟩
    change (g : MatZ) * B.val = ((g : MatZ) * a) * R.mat
    rw [ha,mul_assoc]
  change C ⟨A,hd⟩
  refine FixedDetMatrices.induction_on (C := C) (by exact_mod_cast hN.ne') ?_ (hm _) (hm _)
  intro B h₁ h₂ h₃ h₄
  exact ⟨⟨B,h₁,h₂,h₃,h₄⟩,1,(one_mul _).symm⟩

theorem eq_of_mul (hN : 0 < N) {A B : Rep N} (g : SL(2,ℤ)) (h : A.mat = (g : MatZ) * B.mat) : A = B := by
  have he (i j : Fin 2) : A.mat i j = g i 0 * B.mat 0 j + g i 1 * B.mat 1 j := by
    rw [h,Matrix.mul_apply,Fin.sum_univ_two]
  have hc : g 1 0 = 0 := by
    have hh := he 1 0
    rw [A.low,B.low,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right B.top_pos.ne'
  have hprod : g 0 0 * g 1 1 = 1 := by simpa only [Matrix.det_fin_two,hc,mul_zero,sub_zero] using g.property
  have ha : 0 < g 0 0 := by
    apply pos_of_mul_pos_left _ B.top_pos.le
    have hh := he 0 0
    rw [B.low,mul_zero,add_zero] at hh
    exact hh ▸ A.top_pos
  have hd : 0 < g 1 1 := pos_of_mul_pos_right (hprod.symm ▸ zero_lt_one) ha.le
  have ha' : g 0 0 = 1 := by
    have hu := mul_le_mul_of_nonneg_left (show 1 ≤ g 1 1 by omega) ha.le
    rw [mul_one,hprod] at hu
    omega
  have hd' : g 1 1 = 1 := by simpa [ha'] using hprod
  have hx : A.mat 0 0 = B.mat 0 0 := by simp [he,ha',B.low]
  have hy : A.mat 1 1 = B.mat 1 1 := by simp [he,hc,hd']
  have hz : A.mat 0 1 = B.mat 0 1 := by
    have hh : A.mat 0 1 % B.mat 1 1 = B.mat 0 1 % B.mat 1 1 := by simp [he,ha']
    rwa [Int.emod_eq_of_lt A.nonneg (hy ▸ A.reduced hN),Int.emod_eq_of_lt B.nonneg (B.reduced hN)] at hh
  apply Subtype.ext
  apply Subtype.ext
  change A.mat = B.mat
  ext i j
  fin_cases i <;> fin_cases j
  · exact hx
  · exact hz
  · exact A.low.trans B.low.symm
  · exact hy

theorem exists_perm (hN : 0 < N) (g : SL(2,ℤ)) :
    ∃ e : Equiv.Perm (Rep N), ∀ A, ∃ a : SL(2,ℤ), A.mat * (g : MatZ) = (a : MatZ) * (e A).mat := by
  have hd (A : Rep N) : (A.mat * (g : MatZ)).det = N := by rw [Matrix.det_mul,g.property,mul_one,A.det]
  choose e a ha using fun A : Rep N => exists_of_det hN _ (hd A)
  have hi : Function.Injective e := by
    intro A B h
    let b := a A * (a B)⁻¹
    have hb : b * a B = a A := inv_mul_cancel_right _ _
    apply eq_of_mul hN b
    have hu : IsUnit (g : MatZ) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [g.property]; exact isUnit_one)
    apply hu.mul_right_cancel
    rw [mul_assoc,ha A,ha B,← mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,hb,h]
  exact ⟨Equiv.ofBijective e ⟨hi,Finite.surjective_of_injective hi⟩,fun A => ⟨a A,ha A⟩⟩

end Rep
end
end ZilberPink.Legendre.CM
