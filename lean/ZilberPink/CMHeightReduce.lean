import ZilberPink.CMClassAction

/-!
# Bounded coefficients after an integral change of marking

Here we retain the change of basis in the discriminant reduction
of CMClassFinite and bound the last coefficient as well.
-/

namespace ZilberPink.Legendre.CM

open UpperHalfPlane MatrixGroups
noncomputable section
variable {z : ℂ} {m : ℕ} {a b c : ℤ}

private theorem frac_smul_mul (g h : SL(2,ℤ)) (hz : 0 < z.im) :
    frac (g*h : SL(2,ℤ)) z = frac g (frac h z) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact frac_mul _ (by rw [h.property]; exact zero_lt_one) hz

theorem Equation.exists_reduced {z : ℂ} {a b c : ℤ} (h : Equation m z a b c) :
    ∃ (g : SL(2,ℤ)) (u v w : ℤ), Equation m (frac g z) u v w ∧ |u| ≤ m ∧ |v| ≤ m ∧ |w| ≤ m := by
  let k := (b+a) / (2*a)
  let B := b-2*a*k
  let C := a*k^2-b*k+c
  let y := z + (k:ℂ)
  have hy : Equation m y a B C := h.shift k
  have ha : 1 ≤ a := by have := h.pos; omega
  have hp : 0 < 2*a := by omega
  have hB : |B| ≤ a := by
    have h₁ := Int.emod_nonneg (b+a) hp.ne'
    have h₂ := Int.emod_lt_of_pos (b+a) hp
    have he : (b+a) % (2*a) = B+a := by rw [Int.emod_def]; unfold B k; ring
    rw [he] at h₁ h₂
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hC := hy.c_pos
  rcases le_or_gt a C with hle | hlt
  · have hb : B^2 ≤ a^2 := by
      rw [← sq_abs B]
      exact pow_le_pow_left₀ (abs_nonneg _) hB _
    have hc : C ≤ (m:ℤ) := by
      have h₁ := mul_le_mul_of_nonneg_left hle h.pos.le
      have h₂ := le_mul_of_one_le_left hC.le ha
      nlinarith only [hy.discr,hb,h₁,h₂,hC]
    refine ⟨trans k,a,B,C,by rw [frac_trans]; exact hy,?_,hB.trans (hle.trans hc),?_⟩
    · rw [abs_of_pos h.pos]; exact hle.trans hc
    · rwa [abs_of_pos hC]
  obtain ⟨g,u,v,w,hg,hu,hv,hw⟩ := Equation.exists_reduced hy.swap
  refine ⟨(g * ModularGroup.S)*trans k,u,v,w,?_,hu,hv,hw⟩
  rw [frac_smul_mul _ _ h.upper,frac_trans,frac_smul_mul _ _ hy.upper]
  simpa only [show frac ModularGroup.S y = -1/y by simp [frac,row,ModularGroup.S]] using hg
termination_by a.toNat
decreasing_by
  change C.toNat < a.toNat
  omega

end
end ZilberPink.Legendre.CM
