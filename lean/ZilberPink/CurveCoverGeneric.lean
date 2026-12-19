import ZilberPink.TupleOrbits
import Mathlib.RingTheory.Localization.Cardinality

/-!
# A complex point generic over a countable field
-/

namespace ZilberPink.Specialization

open Set Cardinal Function
noncomputable section

variable (E : Type) [Field E] [Algebra E ℂ] [Countable E]

theorem embeds_complex_of_countable (K : Type) [Field K] [Countable K] [Algebra E K] :
    Nonempty (K →ₐ[E] ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis E ℂ
  have h₁ : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  have h₂ := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h₁
  have h : #s ≤ #t := mk_le_aleph0.trans (h₂ ▸ h₁.le)
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp h
  let S := Algebra.adjoin E (range (Subtype.val : s → K))
  let f := (ht.1.comp e e.injective).aevalEquiv
  let g : S →ₐ[E] ℂ := (Algebra.adjoin E _).val.comp (hs.1.aevalEquiv.symm.trans f).toAlgHom
  letI : Algebra S ℂ := g.toRingHom.toAlgebra
  haveI : IsScalarTower E S ℂ := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  haveI : FaithfulSMul S ℂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Subtype.val_injective.comp (hs.1.aevalEquiv.symm.trans f).injective)
  haveI : Algebra.IsAlgebraic S K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[S] ℂ).restrictScalars E⟩

theorem exists_point_of_prime {n : ℕ} (I : Ideal (MvPolynomial (Fin n) E)) (hI : I.IsPrime) :
    ∃ x : Fin n → ℂ, ∀ p, MvPolynomial.eval₂ (algebraMap E ℂ) x p = 0 ↔ p ∈ I := by
  letI := hI
  let R := MvPolynomial (Fin n) E
  let A := R ⧸ I
  let K := FractionRing A
  haveI : Countable R := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  haveI : Countable A := (Ideal.Quotient.mk_surjective (I:=I)).countable
  haveI : Countable K := mk_le_aleph0_iff.mp ((FractionRing.cardinalMk A).le.trans mk_le_aleph0)
  obtain ⟨f⟩ := embeds_complex_of_countable E K
  let g := f.comp ((IsScalarTower.toAlgHom E A K).comp (Ideal.Quotient.mkₐ E I))
  refine ⟨fun i => g (MvPolynomial.X i),fun p => ?_⟩
  have hh : MvPolynomial.aeval (fun i => g (MvPolynomial.X i)) = g := by ext; simp
  change MvPolynomial.aeval _ p = 0 ↔ _
  rw [hh]
  change f (algebraMap A K (Ideal.Quotient.mk I p)) = 0 ↔ _
  rw [map_eq_zero_iff f f.injective,map_eq_zero_iff _ (IsFractionRing.injective A K),Ideal.Quotient.eq_zero_iff_mem]

end
end ZilberPink.Specialization
