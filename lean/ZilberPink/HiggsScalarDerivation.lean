import ZilberPink.ArithmeticAutomorphism
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Field derivations detecting transcendental constants

These derivations need not commute with any analytic
limit. They will be applied only to algebraic operations.
-/

namespace ZilberPink

abbrev ArithmeticDerivation := Derivation (algebraicClosure ℚ ℂ) ℂ ℂ

namespace ArithmeticDerivation

open KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section

variable (δ : ArithmeticDerivation)

theorem kills {x : ℂ} (hx : IsAlgebraic ℚ x) : δ x = 0 :=
  δ.map_algebraMap ⟨x,mem_algebraicClosure_iff.mpr hx⟩

private theorem extend_etale (K R : Type) [Field K] [CommRing R] [Algebra K R] [Algebra K ℂ]
    [Algebra R ℂ] [IsScalarTower K R ℂ] [Algebra.FormallyEtale R ℂ] (f : Derivation K R R) :
    ∃ g : Derivation K ℂ ℂ, ∀ z, g (algebraMap R ℂ z) = algebraMap R ℂ (f z) := by
  let L := (Algebra.linearMap R ℂ).comp f.liftKaehlerDifferential
  let E := tensorKaehlerEquivOfFormallyEtale K R ℂ
  refine ⟨((L.liftBaseChange ℂ).comp E.symm.toLinearMap).compDer (D K ℂ),fun z => ?_⟩
  change L.liftBaseChange ℂ (E.symm (D K ℂ (algebraMap R ℂ z))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  change algebraMap R ℂ (f.liftKaehlerDifferential (D K R z)) = _
  rw [f.liftKaehlerDifferential_comp_D]

private def transport {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (e : R ≃ₐ[K] S) (f : Derivation K R R) : Derivation K S S where
  toLinearMap := e.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by change e (f (e.symm 1)) = 0; simp
  leibniz' a b := by
    change e (f (e.symm (a*b))) = a * e (f (e.symm b)) + b * e (f (e.symm a))
    rw [map_mul,f.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply]

theorem basis_partial {K ι : Type} [Field K] [Algebra K ℂ] [DecidableEq ι] {b : ι → ℂ}
    (h : IsTranscendenceBasis K b) (i : ι) : ∃ g : Derivation K ℂ ℂ, ∀ j, g (b j) = if j = i then 1 else 0 := by
  let R := Algebra.adjoin K (Set.range b)
  let S := IntermediateField.adjoin K (Set.range b)
  haveI : Algebra.IsAlgebraic S ℂ := h.isAlgebraic_field
  haveI : Algebra.FormallyEtale S ℂ := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  haveI : Algebra.FormallyEtale R ℂ := Algebra.FormallyEtale.comp R S ℂ
  let e : MvPolynomial ι K ≃ₐ[K] R := h.1.aevalEquiv
  obtain ⟨g,hg⟩ := extend_etale K R (transport e (MvPolynomial.pderiv i))
  refine ⟨g,fun j => ?_⟩
  have he := hg (e (MvPolynomial.X j))
  change g (MvPolynomial.aeval b (MvPolynomial.X j)) =
    algebraMap R ℂ (e (MvPolynomial.pderiv i (e.symm (e (MvPolynomial.X j))))) at he
  rw [MvPolynomial.aeval_X,e.symm_apply_apply] at he
  by_cases hi : j = i
  · subst j;simpa only [if_pos rfl,MvPolynomial.pderiv_X_self,map_one] using he
  simpa only [if_neg hi,MvPolynomial.pderiv_X_of_ne hi,map_zero] using he

private theorem at_basis {K ι : Type} [Field K] [Algebra K ℂ] {b : ι → ℂ}
    (h : IsTranscendenceBasis K b) (i : ι) : ∃ g : Derivation K ℂ ℂ, g (b i) = 1 := by
  classical
  obtain ⟨g,hg⟩ := basis_partial h i
  exact ⟨g,by simpa only [if_pos rfl] using hg i⟩

theorem detects {x : ℂ} (h : ∀ δ : ArithmeticDerivation, δ x = 0) : IsAlgebraic ℚ x := by
  by_contra ht
  let K := algebraicClosure ℚ ℂ
  have hx : Transcendental K x := (show Transcendental ℚ x from ht).algebraicClosure
  have hi : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set ℂ))).mpr hx
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨g,hg⟩ := at_basis hs (⟨x,hsub rfl⟩ : s)
  exact one_ne_zero (hg.symm.trans (h g))

end
end ArithmeticDerivation
end ZilberPink
