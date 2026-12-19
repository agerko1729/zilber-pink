import ZilberPink.PeriodRationalFixed
import ZilberPink.PeriodRationalProjection

/-!
# Scalar candidates for a constructible graph

Each unique value has a rational expression in the input
coordinates and the coefficients of a finite description
of the graph. Equality with any candidate is itself a
constructible condition on the input.
-/

namespace ZilberPink.AffineTest

open Set MvPolynomial

variable {I : Type} [Finite I]

theorem Test.invariant {S : Set (I → ℂ)} (h : Test S) :
    ∃ A : Set ℂ, A.Countable ∧ ∀ σ : ℂ ≃+* ℂ, (∀ u ∈ A, σ u = u) → ∀ x ∈ S, σ ∘ x ∈ S := by
  obtain ⟨F,hF⟩ := h.basic
  let U := ⋃ c : ↥F, insert c.val.f (range c.val.g)
  have hU : U.Finite := finite_iUnion fun c => (finite_range _).insert _
  let A := ⋃ p ∈ U, range (fun m => coeff m p)
  have hA : A.Countable := hU.countable.biUnion fun p _ => countable_range _
  refine ⟨A,hA,fun σ hσ x hx => ?_⟩
  have he (p : Poly I) (hp : p ∈ U) : eval (σ ∘ x) p = σ (eval x p) := by
    have hm : MvPolynomial.map σ.toRingHom p = p := by
      ext m
      rw [coeff_map]
      exact hσ _ (mem_iUnion₂.mpr ⟨p,hp,mem_range_self m⟩)
    have ht := MvPolynomial.map_eval σ.toRingHom x p
    rw [hm] at ht
    exact ht.symm
  obtain ⟨c,hc,hg,hf⟩ := (hF x).mp hx
  apply (hF _).mpr
  refine ⟨c,hc,fun i => ?_,?_⟩
  · rw [he _ (mem_iUnion.mpr ⟨⟨c,hc⟩,mem_insert_of_mem _ (mem_range_self i)⟩),hg,map_zero]
  rw [he _ (mem_iUnion.mpr ⟨⟨c,hc⟩,mem_insert _ _⟩)]
  exact (map_ne_zero σ).mpr hf

def attach (x : I → ℂ) (z : ℂ) : I ⊕ Unit → ℂ := Sum.elim x (fun _ => z)

theorem Test.candidates {S : Set (I ⊕ Unit → ℂ)} (h : Test S) :
    ∃ A : Set (Poly I × Poly I), A.Countable ∧ ∀ x z, (∀ w, attach x w ∈ S ↔ w = z) →
      ∃ p ∈ A, eval x p.2 ≠ 0 ∧ z = eval x p.1 / eval x p.2 := by
  obtain ⟨U,hU,hσ⟩ := h.invariant
  obtain ⟨A,hA,he⟩ := countable_expressions_of_fixed (I := I) hU
  refine ⟨A,hA,fun x z hz => he x z fun σ hs hx => (hz _).mp ?_⟩
  have hm : attach x (σ z) = σ ∘ attach x z := by
    funext i
    cases i with
    | inl i => exact (hx i).symm
    | inr i => rfl
  rw [hm]
  exact hσ σ hs _ ((hz z).mpr rfl)

omit [Finite I] in
theorem Expression.mul {f g : (I → ℂ) → ℂ} (h : Expression f) (hg : Expression g) :
    Expression (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,by simp only [hp,hq,map_mul,implies_true]⟩

theorem Test.matches {S : Set (I ⊕ Unit → ℂ)} (h : Test S) (p : Poly I × Poly I) :
    Test {x | eval x p.2 ≠ 0 ∧ attach x (eval x p.1 / eval x p.2) ∈ S} := by
  let q := fun (z : I ⊕ Unit → ℂ) (a : Poly I) => eval (z ∘ Sum.inl) a
  have hq (a) : Expression (fun z => q z a) := Expression.polynomial (fun i => Expression.proj (Sum.inl i)) a
  let T := S ∩ {z | z (.inr ()) * q z p.2 = q z p.1}
  have ht : Test T := h.inter (Test.eq ((Expression.proj _).mul (hq _)) (hq _))
  let U := ((fun z => z ∘ Sum.inl) '' T)
  have hu : Test U := ht.project Sum.inl
  convert (Test.zero p.2).compl.inter hu using 1
  ext x
  constructor
  · rintro ⟨hn,hx⟩
    exact ⟨hn,attach _ _,⟨hx,div_mul_cancel₀ _ hn⟩,rfl⟩
  rintro ⟨hn,z,⟨hz,he⟩,rfl⟩
  have hh : attach (z ∘ Sum.inl) (eval (z ∘ Sum.inl) p.1 / eval (z ∘ Sum.inl) p.2) = z := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact ((eq_div_iff hn).mpr he).symm
  exact ⟨hn,hh.symm ▸ hz⟩

end ZilberPink.AffineTest
