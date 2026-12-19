import ZilberPink.CMGaloisRoot
import ZilberPink.CMGaloisReduction

/-!
# Frobenius congruence forces conjugacy on a fixed finite set

When an integral polynomial separates two algebraic integers, its
nonzero value at the second survives every large-prime reduction.
If reduction identifies either element with the p-th power of the
other, the polynomial vanishes at both in the residue domain.
Use the minimal polynomial of the first element as the test.
-/

namespace ZilberPink.Legendre.CM

open Polynomial
noncomputable section

private theorem root_mod_prime {p : ℕ} (hp : p.Prime) {K : Type} [CommRing K] [IsDomain K] [CharP K p]
    (f : O →+* K) {x y : O} {n : ℕ} (h : IsIntegral ℤ
      ((((x:ℂ)^p-y)*((x:ℂ)-(y:ℂ)^p))^n / (p:ℂ))) (F : Polynomial ℤ) (hx : aeval x F = 0) :
    f (aeval y F) = 0 := by
  let t : O := ⟨_,h⟩
  have ht : ((x^p-y)*(x-y^p))^n = t*p := by
    apply Subtype.ext
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℂ) ≠ 0)).symm
  have hu := congrArg f ht
  simp only [map_pow,map_mul,map_sub,map_natCast,CharP.cast_eq_zero,mul_zero] at hu
  have hh : (f x^p-f y)*(f x-f y^p) = 0 := by
    by_contra hn
    exact pow_ne_zero n hn hu
  have ha : aeval (f x) F = 0 := (aeval_algHom_apply f.toIntAlgHom x F).trans (by rw [hx,map_zero])
  have hb : aeval (f y) F = f (aeval y F) := aeval_algHom_apply f.toIntAlgHom y F
  rw [← hb]
  rcases mul_eq_zero.mp hh with he | he
  · rw [← sub_eq_zero.mp he,aeval_mod_prime hp,ha,zero_pow hp.ne_zero]
  rw [sub_eq_zero.mp he,aeval_mod_prime hp] at ha
  by_contra hn
  exact pow_ne_zero p hn ha

theorem exists_pair_threshold {x y : ℂ} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ n : ℕ,
      IsIntegral ℤ (((x^p-y)*(x-y^p))^n / (p:ℂ)) → ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  let u : O := ⟨x,hx⟩
  let v : O := ⟨y,hy⟩
  let F := minpoly ℤ x
  have hu : aeval u F = 0 := by
    apply Subtype.ext
    exact (aeval_algHom_apply O.val u F).symm.trans (minpoly.aeval ℤ x)
  by_cases hv : aeval v F = 0
  · have ht : aeval y F = 0 := (aeval_algHom_apply O.val v F).trans (by rw [hv,map_zero])
    exact ⟨0,fun _ _ _ _ _ => automorphism_of_integral_root hx hy ht⟩
  obtain ⟨B,hB⟩ := survives_reduction hv
  refine ⟨B,fun p hp hb n ht => ?_⟩
  obtain ⟨K,hK,hD,hC,⟨f⟩⟩ := exists_reduction hp
  exact (hB p hb K f (root_mod_prime hp f (x := u) (y := v) ht F hu)).elim

theorem exists_threshold {S : Set ℂ} (h : S.Finite) (hi : ∀ x ∈ S, IsIntegral ℤ x) :
    ∃ B : ℕ, ∀ x ∈ S, ∀ y ∈ S, ∀ p : ℕ, p.Prime → B < p → ∀ n : ℕ,
      IsIntegral ℤ (((x^p-y)*(x-y^p))^n / (p:ℂ)) → ∃ σ : ℂ ≃+* ℂ, σ x = y := by
  classical
  letI := h.fintype
  choose b hb using fun a : S × S => exists_pair_threshold (hi _ a.1.property) (hi _ a.2.property)
  refine ⟨Finset.univ.sup b,fun x hx y hy p hp hB n ht => ?_⟩
  let a : S × S := (⟨x,hx⟩,⟨y,hy⟩)
  exact hb a p hp ((Finset.le_sup (f := b) (Finset.mem_univ a)).trans_lt hB) n ht

end
end ZilberPink.Legendre.CM
