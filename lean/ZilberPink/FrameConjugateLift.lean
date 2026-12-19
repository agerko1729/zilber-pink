import ZilberPink.CauchyGateArithmetic

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {L : FieldOfConstants} [NumberField L]
    {N e : ℕ} {U : Matrix I I ℂ}

omit [Fintype I] [DecidableEq I] in
private theorem lift_matrix (hn : 0 < N) (h : MatrixClears L N e U) :
    ∃ T : Matrix I I L, T.map (algebraMap L ℂ) = U ∧
      ∀ i j (w : NumberField.FinitePlace L), w (T i j) ≤ (w (N:L))⁻¹ ^ e := by
  choose a ha hb using fun i j => (h i j).places hn
  exact ⟨a,Matrix.ext ha,hb⟩

theorem lift_inverse (hn : 0 < N) (hu : U.det = 1) (h : MatrixClears L N e U)
    (g : MatrixClears L N e U⁻¹) :
    ∃ T : Matrix I I L, T.map (algebraMap L ℂ) = U ∧ (T⁻¹).map (algebraMap L ℂ) = U⁻¹ ∧ T.det = 1 ∧
      ∀ i j (w : NumberField.FinitePlace L), w (T i j) ≤ (w (N:L))⁻¹ ^ e ∧
        w (T⁻¹ i j) ≤ (w (N:L))⁻¹ ^ e := by
  obtain ⟨T,hT,hv⟩ := lift_matrix hn h
  obtain ⟨S,hS,hw⟩ := lift_matrix hn g
  have hd : T.det = 1 := by
    apply (algebraMap L ℂ).injective
    rw [RingHom.map_det,map_one]
    exact (congrArg Matrix.det hT).trans hu
  have hi : T⁻¹ = S := by
    apply inv_eq_right_inv
    have he : (T*S).map (algebraMap L ℂ) = (1 : Matrix I I L).map (algebraMap L ℂ) := by
      rw [Matrix.map_mul,hT,hS,mul_nonsing_inv _ (by simp [hu])]
      simp
    exact Matrix.ext fun i j => (algebraMap L ℂ).injective (congrFun (congrFun he i) j)
  refine ⟨T,hT,hi.symm ▸ hS,hd,fun i j w => ⟨hv i j w,?_⟩⟩
  rw [hi]
  exact hw i j w

omit [Fintype I] [DecidableEq I] [NumberField L] in
theorem lift_map {T : Matrix I I L} (hT : T.map (algebraMap L ℂ) = U) {τ : L →+* ℂ}
    {σ : ℂ ≃+* ℂ} (he : ∀ x : L, σ (x:ℂ) = τ x) : T.map τ = U.map σ.toRingHom := by
  rw [← hT]
  exact Matrix.ext fun i j => (he (T i j)).symm

end
end ZilberPink.FrameConjugate
