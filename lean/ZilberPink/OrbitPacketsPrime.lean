import ZilberPink.DiskHeightCover
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Every arithmetic prime is a contraction from complex coefficients
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)
open scoped TensorProduct

private theorem over_field {R K : Type} [Field R] [Field K] [Algebra R K]
    (I : Ideal (MvPolynomial (Fin q) R)) [I.IsPrime] :
    ∃ P : PrimeSpectrum (MvPolynomial (Fin q) K), P.asIdeal.comap (MvPolynomial.map (algebraMap R K)) = I := by
  let A := MvPolynomial (Fin q) R
  let B := A ⊗[R] K
  have : Module.FaithfullyFlat R K := by infer_instance
  have : Module.FaithfullyFlat A B := inferInstanceAs (Module.FaithfullyFlat A (A ⊗[R] K))
  let f : K →ₐ[R] B := Algebra.TensorProduct.includeRight
  let ρ := eval₂Hom f.toRingHom (fun i : Fin q => algebraMap A B (X i))
  have h : ρ.comp (MvPolynomial.map (algebraMap R K)) = algebraMap A B := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,map_C,show ρ (C _) = _ from eval₂Hom_C ..]
      exact (DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R:=R) (A:=A) (B:=K)) a).symm
    intro i
    rw [RingHom.comp_apply,map_X]
    exact eval₂Hom_X' ..
  obtain ⟨J,hJ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A:=A) (B:=B) ⟨I,inferInstance⟩
  refine ⟨PrimeSpectrum.comap ρ J,?_⟩
  change J.asIdeal.comap (ρ.comp (MvPolynomial.map (algebraMap R K))) = I
  rw [h]
  exact congrArg PrimeSpectrum.asIdeal hJ

theorem exists_prime (I : Ideal (Poly E q)) [I.IsPrime] : ∃ P : PrimeChart.Spec q, ideal E P = I :=
  over_field I

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine
