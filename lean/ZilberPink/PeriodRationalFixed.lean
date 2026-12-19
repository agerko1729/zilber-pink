import ZilberPink.ComplexRational
import Mathlib.Data.Finsupp.Encodable
import ZilberPink.PeriodRationalConstructible
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Countable rational expressions for a fixed coordinate

Values fixed by every field automorphism fixing the entries
of a tuple and countably many parameters are rational
expressions in the entries and the parameters.
-/

namespace ZilberPink.AffineTest

open Set MvPolynomial

theorem mem_field_of_fixed (K : IntermediateField ℚ ℂ) (z : ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ K, σ x = x) → σ z = z) : z ∈ K := by
  have ha : IsAlgebraic K z := by
    by_contra hn
    obtain ⟨σ,hσ⟩ := exists_complex_algAut_translate hn
    have he := h σ.toRingEquiv (fun x hx => σ.commutes ⟨x,hx⟩)
    exact one_ne_zero (add_eq_left.mp (hσ.symm.trans he))
  let L := algebraicClosure K ℂ
  let t : L := ⟨z,mem_algebraicClosure_iff.mpr ha⟩
  haveI : IsAlgClosure K L := algebraicClosure.isAlgClosure K ℂ
  haveI : IsGalois K L := ⟨⟩
  have ht : ∀ τ : L ≃ₐ[K] L, τ t = t := by
    intro τ
    obtain ⟨σ,hσ⟩ := extend_to_complex τ.toRingEquiv
    have hs : ∀ x ∈ K, σ x = x := by
      intro x hx
      let a : K := ⟨x,hx⟩
      exact (hσ (algebraMap K L a)).trans (congrArg (algebraMap L ℂ) (τ.commutes a))
    exact Subtype.ext ((hσ t).symm.trans (h σ hs))
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr ht
  have he : (q:ℂ) = z := congrArg Subtype.val hq
  exact he ▸ q.property

variable {I : Type} [Finite I] {S : Set ℂ}

theorem countable_expressions_of_fixed (hS : S.Countable) :
    ∃ A : Set (Poly I × Poly I), A.Countable ∧ ∀ (x : I → ℂ) (z : ℂ),
      (∀ σ : ℂ ≃+* ℂ, (∀ u ∈ S, σ u = u) → (∀ i, σ (x i) = x i) → σ z = z) →
      ∃ p ∈ A, eval x p.2 ≠ 0 ∧ z = eval x p.1 / eval x p.2 := by
  classical
  letI : Countable S := hS.to_subtype
  let J := S ⊕ I
  let R := MvPolynomial J ℚ
  letI : Countable R := AddMonoidAlgebra.coeff_injective.countable
  let a := fun (x : I → ℂ) => Sum.elim (Subtype.val : S → ℂ) x
  have he (i : J) : Expression (fun x => a x i) := by
    cases i with
    | inl i => exact Expression.const i.val
    | inr i => exact Expression.proj i
  have hv (p : R) : Expression (fun x => aeval (a x) p) := by
    obtain ⟨q,hq⟩ := Expression.polynomial he (MvPolynomial.map (algebraMap ℚ ℂ) p)
    exact ⟨q,fun x => by rw [← hq]; dsimp only; rw [eval_map]; rfl⟩
  choose q hq using hv
  dsimp only at hq
  let b := fun u : R × R => (q u.1,q u.2)
  refine ⟨insert (0,1) (range b),(countable_range b).insert _,fun x z h => ?_⟩
  let K := IntermediateField.adjoin ℚ (range (a x))
  have hi (i : J) : a x i ∈ K := IntermediateField.subset_adjoin _ _ (mem_range_self i)
  have hz : z ∈ K := mem_field_of_fixed K z fun σ hσ =>
    h σ (fun u hu => hσ _ (hi (.inl ⟨u,hu⟩))) (fun i => hσ _ (hi (.inr i)))
  obtain ⟨s,t,hst⟩ := (IntermediateField.mem_adjoin_range_iff ℚ (a x) z).mp hz
  rw [hq s x,hq t x] at hst
  by_cases ht : eval x (q t) = 0
  · refine ⟨(0,1),mem_insert _ _,by simp,?_⟩
    simp only [ht,div_zero] at hst
    simp [hst]
  exact ⟨b (s,t),mem_insert_of_mem _ (mem_range_self _),ht,hst⟩

end ZilberPink.AffineTest
