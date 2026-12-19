import Mathlib.RingTheory.Nullstellensatz

/-!
# Simultaneous specialization over an algebraically closed field

Any collection of polynomial equations satisfied in a
field remains satisfiable in the ground field, retaining
one nonvanishing polynomial. The variables are finite.
-/

namespace ZilberPink.OrbitDescent

open MvPolynomial Set

variable {K L I J : Type} [Field K] [IsAlgClosed K] [Field L] [Finite I] [Finite J]

theorem specialize_open (f : MvPolynomial I K →+* L) (d : MvPolynomial I K) (hd : f d ≠ 0) :
    ∃ a : I → K, eval a d ≠ 0 ∧ ∀ p, f p = 0 → eval a p = 0 := by
  let U := RingHom.ker f
  have h : d ∉ vanishingIdeal K (zeroLocus K U) := by
    rw [vanishingIdeal_zeroLocus_eq_radical]
    rintro ⟨n, hn⟩
    have he : f (d ^ n) = 0 := hn
    rw [map_pow] at he
    exact pow_ne_zero n hd he
  by_contra! hn
  apply h
  intro a ha
  by_contra he
  obtain ⟨p, hp, hp'⟩ := hn a he
  exact hp' (ha p hp)

theorem specialize_pair (f : MvPolynomial I K →+* L) (g : MvPolynomial J K →+* L)
    (hc : f.comp C = g.comp C) (d : MvPolynomial I K) (e : MvPolynomial J K)
    (hd : f d ≠ 0) (he : g e ≠ 0) :
    ∃ (a : I → K) (b : J → K), eval a d ≠ 0 ∧ eval b e ≠ 0 ∧
      ∀ p q, f p = g q → eval a p = eval b q := by
  let h := eval₂Hom (f.comp C) (Sum.elim (fun i => f (X i)) (fun j => g (X j)))
  have hl : h.comp (rename Sum.inl).toRingHom = f := by
    ext <;> simp [h]
  have hr : h.comp (rename Sum.inr).toRingHom = g := by
    ext <;> simp [h, hc]
  have hf (p) : h (rename Sum.inl p) = f p := DFunLike.congr_fun hl p
  have hg (p) : h (rename Sum.inr p) = g p := DFunLike.congr_fun hr p
  obtain ⟨u, hu, hz⟩ := specialize_open h (rename Sum.inl d * rename Sum.inr e)
    (by rw [map_mul, hf, hg]; exact mul_ne_zero hd he)
  rw [map_mul, eval_rename, eval_rename, mul_ne_zero_iff] at hu
  refine ⟨u ∘ Sum.inl, u ∘ Sum.inr, hu.1, hu.2, fun p q hp => ?_⟩
  have hh := hz (rename Sum.inl p - rename Sum.inr q) (by rw [map_sub, hf, hg, hp, sub_self])
  rwa [map_sub, eval_rename, eval_rename, sub_eq_zero] at hh

end ZilberPink.OrbitDescent
