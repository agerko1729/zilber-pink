import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# The fixed field of the complex field automorphisms

An automorphism of the polynomial algebra on a transcendence basis
extends to the algebraic closure. Translating the variables moves
any given transcendental number. Acting on the coefficients extends
each Galois automorphism of the algebraic numbers to the complex
numbers. These field automorphisms need not be continuous.
-/

namespace ZilberPink

private theorem extend_on_basis {F ι : Type} [Field F] [Algebra F ℂ]
    {b : ι → ℂ} (hb : IsTranscendenceBasis F b)
    (e : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ σ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι F,
      σ (MvPolynomial.aeval b p) = MvPolynomial.aeval b (e p) := by
  let A := Algebra.adjoin F (Set.range b)
  let a : MvPolynomial ι F ≃+* A := hb.1.aevalEquiv.toRingEquiv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis b hb
  let E := a.symm.trans (e.trans a)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ E, fun p => ?_⟩
  change IsAlgClosure.equivOfEquiv ℂ ℂ E (algebraMap A ℂ (a p)) = algebraMap A ℂ (a (e p))
  rw [IsAlgClosure.equivOfEquiv_algebraMap]
  simp [E]

/-- Extend a field automorphism by fixing a transcendence basis over the field. -/
theorem extend_to_complex {F : Type} [Field F] [Algebra F ℂ] (e : F ≃+* F) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : F, σ (algebraMap F ℂ x) = algebraMap F ℂ (e x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F ℂ
  obtain ⟨σ, hσ⟩ := extend_on_basis hs (MvPolynomial.mapEquiv s e)
  refine ⟨σ, fun x => ?_⟩
  simpa using hσ (MvPolynomial.C x)

/-- Translation on the polynomial algebra moves a given transcendental number. -/
theorem exists_complex_algAut_translate {F : Type} [Field F] [Algebra F ℂ]
    {x : ℂ} (hx : Transcendental F x) :
    ∃ σ : ℂ ≃ₐ[F] ℂ, σ x = x + 1 := by
  have hi : AlgebraicIndepOn F id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set ℂ))).mpr hx
  obtain ⟨s, hsub, hs⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨x, hsub rfl⟩
  let f : MvPolynomial s F →ₐ[F] MvPolynomial s F :=
    MvPolynomial.aeval (fun j => MvPolynomial.X j + 1)
  let g : MvPolynomial s F →ₐ[F] MvPolynomial s F :=
    MvPolynomial.aeval (fun j => MvPolynomial.X j - 1)
  have hfg : f.comp g = AlgHom.id F _ := by
    ext j : 1
    simp [f, g]
  have hgf : g.comp f = AlgHom.id F _ := by
    ext j : 1
    simp [f, g]
  obtain ⟨σ, hσ⟩ := extend_on_basis hs (AlgEquiv.ofAlgHom f g hfg hgf).toRingEquiv
  have hfix (x : F) : σ (algebraMap F ℂ x) = algebraMap F ℂ x := by
    simpa [f] using hσ (MvPolynomial.C x)
  refine ⟨AlgEquiv.ofRingEquiv hfix, ?_⟩
  change σ x = x + 1
  simpa [f, i] using hσ (MvPolynomial.X i)

theorem exists_complex_aut_translate {x : ℂ} (hx : Transcendental ℚ x) :
    ∃ σ : ℂ ≃+* ℂ, σ x = x + 1 := by
  obtain ⟨σ, hσ⟩ := exists_complex_algAut_translate hx
  exact ⟨σ.toRingEquiv, hσ⟩

/-- A complex number fixed by all field automorphisms is rational. -/
theorem rational_of_fixed {x : ℂ} (hx : ∀ σ : ℂ ≃+* ℂ, σ x = x) :
    ∃ q : ℚ, (q : ℂ) = x := by
  have ha : IsAlgebraic ℚ x := by
    by_contra ht
    obtain ⟨σ, hσ⟩ := exists_complex_aut_translate ht
    rw [hx σ] at hσ
    exact one_ne_zero (add_eq_left.mp hσ.symm)
  let K := algebraicClosure ℚ ℂ
  let z : K := ⟨x, mem_algebraicClosure_iff.mpr ha⟩
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ K := ⟨⟩
  have hz : ∀ τ : K ≃ₐ[ℚ] K, τ z = z := by
    intro τ
    obtain ⟨σ, hσ⟩ := extend_to_complex τ.toRingEquiv
    exact Subtype.ext ((hσ z).symm.trans (hx σ))
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hz
  exact ⟨q, congrArg Subtype.val hq⟩

end ZilberPink
