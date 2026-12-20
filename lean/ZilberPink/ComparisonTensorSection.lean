import ZilberPink.HCAdjoint

/-!
# A rational section that intertwines the Hodge tori

The prescribed section of a Hodge quotient need not intertwine
the tori. Use the adjoint for the two polarizations and invert
the resulting automorphism on the quotient.
-/

namespace ZilberPink.Coordinates.MTQuotient

open Matrix
noncomputable section

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
    {P : MTQuotient r s}

private theorem dual_intertwines {K T : Mat r} {L U : Mat s} {A : Matrix (Fin r) (Fin s) ℂ} {c : ℂ}
    (hk : IsUnit (T.transpose*K).det) (ht : T.transpose*K*T = c • K)
    (hu : U.transpose*L*U = c • L) (h : P.q*T = U*P.q) (hp : K*A = P.q.transpose*L) :
    A*U = T*A := by
  have hh : (T.transpose*K)*(A*U) = (T.transpose*K)*(T*A) := by
    calc
      _ = (P.q*T).transpose*L*U := by
        rw [← Matrix.mul_assoc,Matrix.mul_assoc T.transpose,hp,transpose_mul,← Matrix.mul_assoc T.transpose]
      _ = P.q.transpose*(U.transpose*L*U) := by rw [h]; simp only [transpose_mul,Matrix.mul_assoc]
      _ = (T.transpose*K*T)*A := by rw [ht,hu,Matrix.mul_smul,Matrix.smul_mul,hp]
      _ = _ := Matrix.mul_assoc _ _ _
  simpa only [← Matrix.mul_assoc (T.transpose*K)⁻¹ (T.transpose*K),nonsing_inv_mul _ hk,Matrix.one_mul]
    using congrArg (fun X => (T.transpose*K)⁻¹*X) hh

private theorem fixed_inv {A : Mat r} (hA : IsUnit A.det)
    (σ : ℂ ≃+* ℂ) (h : A.map σ = A) : (A⁻¹).map σ = A⁻¹ := by
  symm
  apply inv_eq_right_inv
  simpa only [Matrix.map_mul,h,Matrix.map_one _ (map_zero σ) (map_one σ)] using
    congrArg (fun M : Mat r => M.map σ) (mul_nonsing_inv _ hA)

theorem Compatible.exists_section (h : P.Compatible w a B b C) (hB : Polarized w a Q B) (hC : Polarized w b R C) :
    ∃ A : Matrix (Fin r) (Fin s) ℂ, P.q*A = 1 ∧ (∀ σ : ℂ ≃+* ℂ, A.map σ = A) ∧
      ∀ z : ℂ, z ≠ 0 → A*torusOperator w b C z = torusOperator w a B z*A := by
  let K := Q.map (algebraMap ℚ ℂ)
  let L := R.map (algebraMap ℚ ℂ)
  let A := K⁻¹ * P.q.transpose * L
  have hk : IsUnit K.det := hB.form_unit
  have hl : IsUnit L.det := hC.form_unit
  have hp : K*A = P.q.transpose*L := by
    simp only [A,← Matrix.mul_assoc,mul_nonsing_inv _ hk,Matrix.one_mul]
  have hf (σ : ℂ ≃+* ℂ) : A.map σ = A := by
    have he : K.map σ = K := by ext i j; simp [K]
    have he' : L.map σ = L := by ext i j; simp [L]
    simp only [A,Matrix.map_mul,transpose_map,P.rational_q,he',fixed_inv hk σ he]
  have hi : Function.Injective A.mulVec := by
    have he : (L⁻¹ * P.sectionMap.transpose * K) * A = 1 := by
      rw [Matrix.mul_assoc,hp,Matrix.mul_assoc L⁻¹,← Matrix.mul_assoc P.sectionMap.transpose,
        ← transpose_mul,P.right_inv,transpose_one,Matrix.one_mul,nonsing_inv_mul _ hl]
    intro v u hh
    simpa only [mulVec_mulVec,he,one_mulVec] using congrArg (L⁻¹ * P.sectionMap.transpose * K).mulVec hh
  have ht (z : ℂ) (hz : z ≠ 0) : A*torusOperator w b C z = torusOperator w a B z*A := by
    apply dual_intertwines _ (hB.torusOperator_pull hz) (hC.torusOperator_pull hz) (h z hz) hp
    rw [det_mul,det_transpose]
    exact (isUnit_iff_ne_zero.mpr (torus_invertible _ _ _ hB.basis (torusOperator_mem _ _ _ hB.basis hz))).mul hk
  let D := P.q*A
  have hd : IsUnit D.det := by
    have hr := restricted_form_unit hB hf hi (ht _ Complex.I_ne_zero)
    change IsUnit (A.transpose*K*A).det at hr
    rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,← transpose_mul,det_mul,det_transpose] at hr
    exact isUnit_of_mul_isUnit_left hr
  refine ⟨A*D⁻¹,by rw [← Matrix.mul_assoc,mul_nonsing_inv _ hd],fun σ => ?_,fun z hz => ?_⟩
  · have he : D.map σ = D := by simp only [D,Matrix.map_mul,P.rational_q,hf]
    rw [Matrix.map_mul,hf,fixed_inv hd _ he]
  let U := torusOperator w b C z
  have he : D*U = U*D := by
    dsimp only [D,U]
    rw [Matrix.mul_assoc,ht z hz,← Matrix.mul_assoc,h z hz,Matrix.mul_assoc]
  have he' : D⁻¹*U = U*D⁻¹ := by
    have hh := congrArg (fun X : Mat s => D⁻¹*X*D⁻¹) he
    simpa only [← mul_assoc D⁻¹ D,nonsing_inv_mul _ hd,one_mul,mul_assoc,mul_nonsing_inv _ hd,mul_one] using hh.symm
  rw [Matrix.mul_assoc,he',← Matrix.mul_assoc,ht z hz,Matrix.mul_assoc]

end
end ZilberPink.Coordinates.MTQuotient
