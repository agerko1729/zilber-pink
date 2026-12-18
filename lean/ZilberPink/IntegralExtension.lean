import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp

namespace ZilberPink.PrimeChart

/-- A complex point extends across any injective integral extension.
Lying over gives a domain integral over its image of the scalars. -/
theorem lift_point {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (hi : Function.Injective (algebraMap A B))
    [Algebra.IsIntegral A B] (f : A →ₐ[ℂ] ℂ) :
    ∃ g : B →ₐ[ℂ] ℂ, ∀ a, g (algebraMap A B a) = f a := by
  let P := RingHom.ker f.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hP : (⊥ : Ideal B).comap (algebraMap A B) ≤ P := by
    change RingHom.ker (algebraMap A B) ≤ P
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]
    exact bot_le
  obtain ⟨Q, _, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hP
  have : Q.IsPrime := hQ
  let K := B ⧸ Q
  have heq (a : A) : algebraMap A K a = algebraMap ℂ K (f a) := by
    have ha : a - algebraMap ℂ A (f a) ∈ P := by
      change f (a - algebraMap ℂ A (f a)) = 0
      simp
    rw [← he] at ha
    change algebraMap A B (a - algebraMap ℂ A (f a)) ∈ Q at ha
    rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ A B] at ha
    exact Ideal.Quotient.eq.mpr ha
  have hiK : (algebraMap A K).IsIntegral :=
    (Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ A Q) (Ideal.Quotient.mkₐ_surjective A Q)).isIntegral
  have hcomp : algebraMap A K = (algebraMap ℂ K).comp f.toRingHom := RingHom.ext heq
  rw [hcomp] at hiK
  have hint := RingHom.IsIntegral.tower_top f.toRingHom (algebraMap ℂ K) hiK
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ K) (IsAlgClosed.ringHom_bijective_of_isIntegral _ hint)
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q), fun a => ?_⟩
  change e.symm (algebraMap A K a) = f a
  rw [heq]
  exact e.symm_apply_apply _

end ZilberPink.PrimeChart
