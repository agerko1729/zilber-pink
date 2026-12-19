import ZilberPink.ABLLocus
import ZilberPink.RationalEquations
import ZilberPink.TensorConjugates

/-!
# Independence of rational polynomials on a rational group

A rational polynomial family independent on any samples
over a characteristic-zero field is independent on the
complex group, provided the samples satisfy its rational
equations. This does not require density of the samples.
-/

namespace ZilberPink.RationalLocus

open Set Coordinates MvPolynomial DyadicOrbit.MatrixRows
noncomputable section

variable {I J : Type} [Fintype I] {r : ℕ} (p : I → MvPolynomial (Fin r × Fin r) ℚ)
    (G : Set (Mat r))

private def relations : Submodule ℂ (Matrix I Unit ℂ) where
  carrier := {v | ∀ B ∈ G, ∑ i, v i () * eval₂ (algebraMap ℚ ℂ) (coordinates B) (p i) = 0}
  zero_mem' := by simp
  add_mem' hv hu B hB := by simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib,hv B hB,hu B hB,add_zero]
  smul_mem' c v hv B hB := by simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hv B hB,mul_zero]

private theorem map_relation (hG : RationalGroup G) (σ : ℂ ≃+* ℂ) (v : Matrix I Unit ℂ)
    (hv : v ∈ relations p G) : v.map σ ∈ relations p G := by
  intro B hB
  have he (i : I) : σ (eval₂ (algebraMap ℚ ℂ) (coordinates (B.map σ.symm)) (p i)) =
      eval₂ (algebraMap ℚ ℂ) (coordinates B) (p i) := by
    change σ.toRingHom (eval₂ _ _ _) = _
    rw [eval₂_comp_left]
    congr 1
    · ext; simp
    · exact funext fun j => σ.apply_symm_apply (B j.1 j.2)
  simpa only [map_sum,map_mul,he,map_zero,Matrix.map_apply] using congrArg σ (hv _ (hG.map_mem σ.symm hB))

theorem independent_of_samples (hG : RationalGroup G) {K : Type} [Field K] [CharZero K]
    (T : J → Square K r) (hT : ∀ j, T j ∈ points K G)
    (hi : LinearIndependent K (fun i j => eval₂ (algebraMap ℚ K) (coordinates (T j)) (p i))) :
    LinearIndependent ℂ (fun i (B : G) => eval₂ (algebraMap ℚ ℂ) (coordinates B.val) (p i)) := by
  classical
  have hr : relations p G ≤ ⊥ := by
    rw [← FixedSpan.span_fixed _ (map_relation p G hG),Submodule.span_le]
    rintro v ⟨hv,hf⟩
    have hq (i : I) : ∃ a : ℚ, (a : ℂ) = v i () :=
      rational_of_fixed fun σ => congrFun (congrFun (hf σ) i) ()
    choose a ha using hq
    let q := ∑ i, C (a i) * p i
    have hq (B : Mat r) (hB : B ∈ G) : eval₂ (algebraMap ℚ ℂ) (coordinates B) q = 0 := by
      simp only [q,eval₂_sum,eval₂_mul,eval₂_C]
      change ∑ i, (a i : ℂ) * _ = _
      simp only [ha,hv B hB]
    have hz : ∀ i, (algebraMap ℚ K) (a i) = 0 := by
      apply Fintype.linearIndependent_iff.mp hi
      funext j
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,q,eval₂_sum,eval₂_mul,eval₂_C]
        using (hT j).2 q hq
    change v = 0
    ext i j
    cases j
    rw [← ha,(map_eq_zero_iff _ (algebraMap ℚ K).injective).mp (hz i)]
    simp
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have hv : (fun i _ => a i) ∈ relations p G := by
    intro B hB
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using congrFun ha ⟨B,hB⟩
  exact congrFun (congrFun (hr hv) i) ()

end
end ZilberPink.RationalLocus
