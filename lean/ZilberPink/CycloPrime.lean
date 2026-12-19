import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import ZilberPink.KummerConjugates

/-!
# Integral coordinates and conjugates at prime conductor
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

abbrev field (ζ : ℂ) := IntermediateField.adjoin ℚ {ζ}

variable {p : ℕ} {ζ : ℂ} (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
include hp hζ

theorem minpoly_prime : minpoly ℚ ζ = cyclotomic p ℚ := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  exact (hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos)).symm

theorem degree_prime : (minpoly ℚ ζ).natDegree = p-1 := by
  rw [minpoly_prime hp hζ,natDegree_cyclotomic,Nat.totient_prime hp]

theorem aut_prime {ξ : ℂ} (hξ : IsPrimitiveRoot ξ p) : ∃ σ : ℂ ≃+* ℂ, σ ζ = ξ := by
  let q := cyclotomic p ℚ
  letI : Fact (Irreducible q) := ⟨cyclotomic.irreducible_rat hp.pos⟩
  have he {x : ℂ} (hx : IsPrimitiveRoot x p) : q.eval₂ (algebraMap ℚ ℂ) x = 0 := by
    change aeval x (cyclotomic p ℚ) = 0
    rw [← minpoly_prime hp hx,minpoly.aeval]
  obtain ⟨σ,hσ⟩ := Precision.LineApprox.aut_embeddings
    (AdjoinRoot.lift (algebraMap ℚ ℂ) ζ (he hζ)) (AdjoinRoot.lift (algebraMap ℚ ℂ) ξ (he hξ))
  exact ⟨σ,by simpa only [AdjoinRoot.lift_root] using hσ (AdjoinRoot.root q)⟩

theorem prime_coordinates {x : ℂ} (hx : x ∈ field ζ) (hi : IsIntegral ℤ x) :
    ∃ a : Fin p → ℤ, ∑ j, (a j:ℂ)*ζ^(j:ℕ) = x := by
  let K := field ζ
  let v : K := ⟨x,hx⟩
  let z : K := ⟨ζ,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : IsCyclotomicExtension {p} ℚ K := by
    exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ K hζ).mpr rfl
  have hz : IsPrimitiveRoot z p := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  have hv : IsIntegral ℤ v := (isIntegral_algebraMap_iff (algebraMap K ℂ).injective).mp hi
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hz
  obtain ⟨y,hy⟩ := hcl.isIntegral_iff.mp hv
  have hh : v ∈ Algebra.adjoin ℤ {z} := hy ▸ y.property
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.mem_range] at hh
  obtain ⟨f,hf⟩ := hh
  have he : f.eval₂ (Int.castRingHom ℂ) ζ = x := by
    have h := congrArg (algebraMap K ℂ) hf
    rw [aeval_def,hom_eval₂] at h
    rw [Subsingleton.elim ((algebraMap K ℂ).comp (algebraMap ℤ K)) (Int.castRingHom ℂ)] at h
    exact h
  let g := cyclotomic p ℤ
  have hd : g.natDegree = p-1 := by rw [show g = cyclotomic p ℤ from rfl,natDegree_cyclotomic,Nat.totient_prime hp]
  have hg : g.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    rw [← eval_map,show g = cyclotomic p ℤ from rfl,map_cyclotomic]
    exact hζ.isRoot_cyclotomic hp.pos
  let u := f %ₘ g
  have hd' : u.natDegree < p := (natDegree_modByMonic_le f (cyclotomic.monic _ _)).trans_lt (by rw [hd]; exact Nat.sub_lt hp.pos zero_lt_one)
  have hu : u.eval₂ (Int.castRingHom ℂ) ζ = x := (eval₂_modByMonic_eq_self_of_root hg).trans he
  rw [eval₂_eq_sum_range' _ hd',← Fin.sum_univ_eq_sum_range] at hu
  exact ⟨fun j => u.coeff j,hu⟩

end
end ZilberPink.CycloSpecialization
