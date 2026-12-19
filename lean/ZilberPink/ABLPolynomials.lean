import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Scalar extension of the equations of a set of rational points

Each polynomial decomposes using finitely many coefficients
linearly independent over the rational numbers. Vanishing on
rational points passes to each rational component separately.
-/

namespace ZilberPink.RationalLocus

open MvPolynomial Module Set
noncomputable section

variable {I K : Type} [Field K] [CharZero K]

theorem exists_components (p : MvPolynomial I K) :
    ∃ (d : ℕ) (v : Fin d → K) (q : Fin d → MvPolynomial I ℚ), LinearIndependent ℚ v ∧
      ∀ x, eval x p = ∑ i, eval₂ (algebraMap ℚ K) x (q i) * v i := by
  classical
  let H := Submodule.span ℚ (Set.range (fun e : p.support => p.coeff e.val))
  haveI : FiniteDimensional ℚ H := Module.Finite.span_of_finite ℚ (finite_range _)
  let b := Module.finBasis ℚ H
  let v := H.subtype ∘ b
  let a := fun e : p.support => (⟨p.coeff e.val,Submodule.subset_span ⟨e,rfl⟩⟩ : H)
  let q := fun i => ∑ e : p.support, monomial e.val (b.repr (a e) i)
  refine ⟨_,v,q,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),fun x => ?_⟩
  have he (e : p.support) : ∑ i, algebraMap ℚ K (b.repr (a e) i) * v i = p.coeff e.val := by
    have ht := congrArg H.subtype (b.sum_repr (a e))
    simpa only [map_sum,map_smul,Algebra.smul_def,v,Function.comp_apply,Submodule.subtype_apply] using ht
  have h : p = ∑ e : p.support, monomial e.val (p.coeff e.val) :=
    p.as_sum.trans (Finset.sum_coe_sort p.support (fun e => monomial e (p.coeff e))).symm
  conv_lhs => rw [h,map_sum]
  simp only [q,eval₂_sum,Finset.sum_mul,eval₂_monomial,eval_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← he,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_right_comm _ _ _)

theorem extension {J : Type} (R : J → I → ℚ) (x : I → K)
    (h : ∀ q : MvPolynomial I ℚ, (∀ j, eval (R j) q = 0) → eval₂ (algebraMap ℚ K) x q = 0)
    (p : MvPolynomial I K) (hp : ∀ j, eval (algebraMap ℚ K ∘ R j) p = 0) : eval x p = 0 := by
  obtain ⟨d,v,q,hv,he⟩ := exists_components p
  have ht (j) : ∀ i, eval (R j) (q i) = 0 := by
    have hz := (he (algebraMap ℚ K ∘ R j)).symm.trans (hp j)
    simp only [← eval₂_comp,← Algebra.smul_def] at hz
    exact Fintype.linearIndependent_iff.mp hv _ hz
  rw [he]
  exact Finset.sum_eq_zero fun i _ => by rw [h (q i) (fun j => ht j i),zero_mul]

end
end ZilberPink.RationalLocus
