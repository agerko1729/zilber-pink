import ZilberPink.ScottModule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finitely many similarity classes with a common annihilating polynomial
-/

namespace ZilberPink.Scott

open Module Function Polynomial
noncomputable section

variable {K : Type} [Field K] {r : ℕ}

theorem similar_of_polyModule {A B : Mat K r}
    (e : PolyModule B ≃ₗ[Polynomial K] PolyModule A) :
    ∃ Q : Mat K r, IsUnit Q ∧ A * Q = Q * B := by
  let u := AEval'.of (Matrix.toLinAlgEquiv' B)
  let v := AEval'.of (Matrix.toLinAlgEquiv' A)
  let f := u.trans ((e.restrictScalars K).trans v.symm)
  let Q := LinearMap.toMatrix' f.toLinearMap
  have hf (x : Fin r → K) : Q.mulVec x = f x := LinearMap.toMatrix'_mulVec _ _
  refine ⟨Q,Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => f.injective (by rwa [hf,hf] at h)),?_⟩
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hf,hf]
  change Matrix.toLinAlgEquiv' A (v.symm (e (u x))) =
    v.symm (e (u (Matrix.toLinAlgEquiv' B x)))
  rw [← AEval'.of_symm_X_smul,← AEval'.X_smul_of,e.map_smul]

theorem finite_similarity {I : Type} (A : I → Mat K r) (q : Polynomial K)
    (hq : q ≠ 0) (ha : ∀ i, aeval (A i) q = 0) :
    ∃ (T : Type) (_ : Finite T) (f : I → T), ∀ i j, f i = f j →
      ∃ Q : Mat K r, IsUnit Q ∧ A i * Q = Q * A j := by
  obtain ⟨T,hT,f,hf⟩ := code_of_annihilator A q hq ha
  exact ⟨T,hT,f,fun i j he => similar_of_polyModule (hf j i he.symm).some⟩

theorem finite_unipotent_power {I : Type} (A : I → Mat K r) {m : ℕ} (hm : 0 < m)
    (ha : ∀ i, (A i ^ m - 1)^r = 0) :
    ∃ (T : Type) (_ : Finite T) (f : I → T), ∀ i j, f i = f j →
      ∃ Q : Mat K r, IsUnit Q ∧ A i * Q = Q * A j := by
  refine finite_similarity A ((X^m - 1)^r) (pow_ne_zero _ ?_) ?_
  · intro he
    have h := congrArg (Polynomial.eval (0:K)) he
    simp [hm.ne'] at h
  intro i
  simp only [map_pow,map_sub,aeval_X,map_one,ha]

end
end ZilberPink.Scott
