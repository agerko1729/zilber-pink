import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Detecting invariance of a minimal prime by finitely many derivatives

Suppose a fixed power of each element of the radical belongs
to the ideal. If the derivatives of that order of all elements
of the ideal lie in a minimal prime, the derivation preserves
the prime.
-/

namespace ZilberPink.Separation

variable {R : Type*} [CommRing R] {I P : Ideal R}

private theorem separate_minimal [IsNoetherianRing R] (hp : P ∈ I.minimalPrimes) :
    ∃ s ∉ P, ∀ x ∈ P, s*x ∈ I.radical := by
  classical
  have hh (F : Finset (Ideal R)) (hf : ∀ Q ∈ F, Q ∈ I.minimalPrimes) :
      ∃ s ∉ P, ∀ Q ∈ F, Q ≠ P → s ∈ Q := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1,hp.isPrime.one_notMem,by simp⟩
    | @insert Q F hQ ih =>
      obtain ⟨s,hs,h⟩ := ih (fun T hT => hf T (Finset.mem_insert_of_mem hT))
      by_cases he : Q = P
      · exact ⟨s,hs,fun T hT hn => h T ((Finset.mem_insert.mp hT).resolve_left (fun h' => hn (h'.trans he))) hn⟩
      have hQP : ¬ Q ≤ P := fun hl => he (le_antisymm hl (hp.2 (hf Q (Finset.mem_insert_self ..)).1 hl))
      obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hQP
      refine ⟨t*s,hp.isPrime.mul_notMem ht' hs,fun T hT hn => ?_⟩
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact T.mul_mem_right _ ht
      · exact T.mul_mem_left _ (h T hT hn)
  let F := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).toFinset
  obtain ⟨s,hs,h⟩ := hh F (by simp [F])
  refine ⟨s,hs,fun x hx => ?_⟩
  rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
  intro Q hQ
  by_cases he : Q = P
  · subst Q
    exact P.mul_mem_left _ hx
  exact Q.mul_mem_right _ (h Q (by simpa [F] using hQ) he)

variable [Algebra ℂ R] (D : Derivation ℂ R R)

private theorem transverse_pow [hP : P.IsPrime] {g : R} (hg : g ∈ P) (hd : D g ∉ P) (m : ℕ)
    {a : R} (ha : a ∉ P) : (D^[m]) (g^m*a) ∉ P := by
  induction m generalizing a with
  | zero => simpa using ha
  | succ m ih =>
    have hu : IsUnit (↑(m+1) : R) := by
      have ht : IsUnit (↑(m+1) : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero m)
      simpa only [map_natCast] using ht.map (algebraMap ℂ R)
    have hh : D (g^(m+1)*a) = g^m * (g * D a + (↑(m+1) : R) * D g * a) := by
      rw [D.leibniz,D.leibniz_pow,Nat.add_sub_cancel]
      simp only [smul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
    rw [Function.iterate_succ_apply,hh]
    apply ih
    intro he
    have hbad := P.sub_mem he (P.mul_mem_right (D a) hg)
    rw [add_sub_cancel_left] at hbad
    exact hP.mul_notMem (hP.mul_notMem (P.notMem_of_isUnit hu) hd) ha hbad

theorem stable_minimal_of_derivatives [IsNoetherianRing R] (hp : P ∈ I.minimalPrimes)
    {N : ℕ} (hN : ∀ x ∈ I.radical, x^N ∈ I) (hD : ∀ x ∈ I, (D^[N]) x ∈ P) :
    ∀ x ∈ P, D x ∈ P := by
  have : P.IsPrime := hp.isPrime
  obtain ⟨s,hs,he⟩ := separate_minimal hp
  intro x hx
  have hy : D (s*x) ∈ P := by
    by_contra hn
    have hh := transverse_pow D (P.mul_mem_left s hx) hn N P.one_notMem
    rw [mul_one] at hh
    exact hh (hD _ (hN _ (he x hx)))
  rw [D.leibniz,smul_eq_mul,smul_eq_mul] at hy
  have hj := P.sub_mem hy (P.mul_mem_right (D s) hx)
  rw [add_sub_cancel_right] at hj
  exact (hp.isPrime.mem_or_mem hj).resolve_left hs

end ZilberPink.Separation
