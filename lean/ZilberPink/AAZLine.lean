import ZilberPink.Detector

/-!
# The fiber of a projective detector section
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ} {P Q : Mat r} {v : Word r m k → ℂ}

theorem rho_recover {P : Mat r} (hP : P.det ≠ 0) (v : Word r m k → ℂ) :
    (rho m k P⁻¹).mulVec ((rho m k P).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec,← rho_mul,P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hP),rho_one,Matrix.one_mulVec]

private theorem rho_nonzero (hP : P.det ≠ 0) (hv : v ≠ 0) : (rho m k P).mulVec v ≠ 0 := by
  intro he
  exact hv (by rw [← rho_recover hP v,he,Matrix.mulVec_zero])

theorem scalar_of_projective_section (hP : P.det ≠ 0) (hQ : Q.det ≠ 0) (hv : v ≠ 0)
    (s : Word r m k → ℂ) (c : ℂ) (hc : c ≠ 0) (hs : s = c • (rho m k P).mulVec v)
    (he : ∀ i j, (rho m k Q).mulVec v i * s j = (rho m k Q).mulVec v j * s i) :
    ∃ a : ℂ, a ≠ 0 ∧ (rho m k (P⁻¹ * Q)).mulVec v = a • v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show s ≠ 0 by rw [hs]; exact smul_ne_zero hc (rho_nonzero hP hv))
  let a := (rho m k Q).mulVec v j / s j
  have ha : (rho m k Q).mulVec v = a • s := by
    funext i
    change (rho m k Q).mulVec v i = (rho m k Q).mulVec v j / s j * s i
    rw [div_mul_eq_mul_div,eq_div_iff hj]
    exact he i j
  have hn : a ≠ 0 := fun h => rho_nonzero hQ hv (by rw [ha,h,zero_smul])
  refine ⟨a*c,mul_ne_zero hn hc,?_⟩
  rw [rho_mul,← Matrix.mulVec_mulVec,ha,hs,smul_smul,Matrix.mulVec_smul,rho_recover hP]

end ZilberPink.Coordinates.Tensor
