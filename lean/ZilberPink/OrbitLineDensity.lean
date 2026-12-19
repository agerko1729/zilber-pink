import ZilberPink.OrbitPacketsPrime
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Density of arithmetic generic points on all complex components

Flat going down puts a prime with the same arithmetic contraction
through each complex point of the contracted equations.
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)
open scoped TensorProduct

private theorem prime_through {R K : Type} [Field R] [Field K] [Algebra R K]
    (I : Ideal (MvPolynomial (Fin q) R)) [I.IsPrime] (v : Fin q → K)
    (hv : ∀ p ∈ I, eval₂ (algebraMap R K) v p = 0) :
    ∃ P : PrimeSpectrum (MvPolynomial (Fin q) K), P.asIdeal.comap (MvPolynomial.map (algebraMap R K)) = I ∧
      ∀ p ∈ P.asIdeal, eval v p = 0 := by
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
  let a : A →ₐ[R] K := aeval v
  let g : B →ₐ[R] K := Algebra.TensorProduct.lift a (AlgHom.id R K) (fun _ _ => Commute.all _ _)
  have hleft (p : A) : g (algebraMap A B p) = a p :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft a (AlgHom.id R K) (fun _ _ => Commute.all _ _)) p
  have hright (x : K) : g (f x) = x :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight' a (AlgHom.id R K) (fun _ _ => Commute.all _ _)) x
  have he : g.toRingHom.comp ρ = eval v := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,show ρ (C x) = f x from eval₂Hom_C ..,eval_C]
      exact hright x
    intro i
    rw [RingHom.comp_apply,show ρ (X i) = _ from eval₂Hom_X' ..,eval_X]
    exact (hleft _).trans (aeval_X v i)
  let J := RingHom.ker g.toRingHom
  have : J.IsPrime := RingHom.ker_isPrime _
  have hi : I ≤ J.under A := fun p hp => (hleft p).trans (hv p hp)
  obtain ⟨Q,hQ,hp,hp'⟩ := Ideal.exists_ideal_le_liesOver_of_le J hi
  refine ⟨PrimeSpectrum.comap ρ ⟨Q,hp⟩,?_,fun p hv => ?_⟩
  · change Q.comap (ρ.comp (MvPolynomial.map (algebraMap R K))) = I
    rw [h]
    exact hp'.over.symm
  rw [← he]
  exact hQ hv

theorem exists_prime_through {v : Vec q} (hv : v ∈ Zeros E P) :
    ∃ Q : PrimeChart.Spec q, ideal E Q = ideal E P ∧ v ∈ PrimeChart.locus Q :=
  prime_through (ideal E P) v hv

theorem zeros_subset_closure_generic [NumberField E] : Zeros E P ⊆ closure {v | Generic E P v} := by
  intro v hv
  obtain ⟨Q,hQ,hv'⟩ := exists_prime_through E P hv
  refine mem_closure_iff.mpr fun U hU h => ?_
  obtain ⟨z,hz,he⟩ := exists_generic E Q hU ⟨v,hv',h⟩
  exact ⟨z,hz.2,fun p => by rw [← hQ]; exact he p⟩

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine
