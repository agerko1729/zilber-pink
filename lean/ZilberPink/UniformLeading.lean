import ZilberPink.LeadingSpecialization
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Uniform degree bounds for leading monomials

Noetherian induction treats the specializations killing one of the finitely many
leading coefficients. Apply it to a polynomial ring of universal coefficients.
-/

noncomputable section

open MvPolynomial

namespace ZilberPink.Elimination

variable {σ R : Type} [Finite σ] [CommRing R] [IsNoetherianRing R] (m : MonomialOrder σ)

private theorem uniform_above (J : Ideal (MvPolynomial σ R)) (I : Ideal R) :
    ∃ N : ℕ, ∀ φ : R →+* ℂ, Function.Surjective φ → I ≤ RingHom.ker φ →
      LeadsBounded m (J.map (map φ)) N := by
  classical
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    let π := Ideal.Quotient.mk I
    obtain ⟨N, T, hT, hN⟩ := good_specializations m (J.map (map π))
    have hx : ∀ t : T, ∃ x, π x = t.val := fun t => Ideal.Quotient.mk_surjective _
    choose x hx using hx
    let K (t : T) := I ⊔ Ideal.span {x t}
    have hlt (t : T) : I < K t := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro he
      have ht : x t ∈ K t := (show Ideal.span {x t} ≤ K t from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton _))
      have hzero : π (x t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (he.symm ▸ ht)
      exact hT _ t.property ((hx t).symm.trans hzero)
    choose n hn using fun t => ih (K t) (hlt t)
    refine ⟨max N (Finset.univ.sup n), ?_⟩
    intro φ hφ hker
    by_cases h : ∃ t, φ (x t) = 0
    · obtain ⟨t, ht⟩ := h
      have hk : K t ≤ RingHom.ker φ := sup_le hker (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ht)))
      exact (hn t φ hφ hk).mono ((Finset.le_sup (f := n) (Finset.mem_univ t)).trans
        (le_max_right _ _))
    · have hzero : ∀ a ∈ I, φ a = 0 := fun a ha => RingHom.mem_ker.mp (hker ha)
      let ψ := Ideal.Quotient.lift I φ hzero
      have hψ : Function.Surjective ψ := Ideal.Quotient.lift_surjective_of_surjective I hzero hφ
      have ht : ∀ t ∈ T, ψ t ≠ 0 := by
        intro t ht he
        apply h
        refine ⟨⟨t, ht⟩, ?_⟩
        change ψ (π (x ⟨t, ht⟩)) = 0
        rw [hx]
        exact he
      have he : (map ψ : MvPolynomial σ (R ⧸ I) →+* MvPolynomial σ ℂ).comp (map π) =
          map φ := by
        apply RingHom.ext
        intro a
        exact map_map π ψ a
      have hh := hN ψ hψ ht
      rw [Ideal.map_map, he] at hh
      exact hh.mono (le_max_left _ _)

theorem uniform_specialization (J : Ideal (MvPolynomial σ R)) :
    ∃ N : ℕ, ∀ φ : R →+* ℂ, Function.Surjective φ → LeadsBounded m (J.map (map φ)) N := by
  obtain ⟨N, hN⟩ := uniform_above m J ⊥
  exact ⟨N, fun φ hφ => hN φ hφ bot_le⟩

theorem uniform_leading (ι : Type) [Finite ι] (b : ℕ) :
    ∃ N : ℕ, ∀ f : ι → MvPolynomial σ ℂ, (∀ i, (f i).totalDegree ≤ b) →
      LeadsBounded m (Ideal.span (Set.range f)) N := by
  classical
  let A := (Finsupp.finite_of_degree_le (σ := σ) b).toFinset
  let g (i : ι) : MvPolynomial σ (MvPolynomial (ι × ↥A) ℂ) :=
    ∑ a : A, monomial a.val (X (i, a))
  obtain ⟨N, hN⟩ := uniform_specialization m (Ideal.span (Set.range g))
  refine ⟨N, ?_⟩
  intro f hf
  let φ := eval (fun ia : ι × ↥A => coeff ia.2.val (f ia.1))
  have hφ : Function.Surjective φ := fun z => ⟨C z, eval_C z⟩
  have he (i : ι) : map φ (g i) = f i := by
    have hs : (f i).support ⊆ A := by
      intro a ha
      exact Set.Finite.mem_toFinset _ |>.mpr ((le_totalDegree ha).trans (hf i))
    simp only [g, map_sum, map_monomial, φ, eval_X]
    rw [Finset.sum_coe_sort A (fun v => monomial v (coeff v (f i)))]
    exact (Finset.sum_subset hs (fun a _ ha => by
      rw [notMem_support_iff.mp ha, monomial_zero])).symm.trans (support_sum_monomial_coeff _)
  have hr : (map φ) '' Set.range g = Set.range f := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext he)
  have h := hN φ hφ
  rwa [Ideal.map_span, hr] at h

end ZilberPink.Elimination
