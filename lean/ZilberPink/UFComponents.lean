import Mathlib.RingTheory.Nullstellensatz
import ZilberPink.AffineClosure

/-!
# Components of affine polynomial zero sets

Minimal primes of the vanishing ideal label the maximal prime
loci inside the zero set. A principal open in each component
avoids all the other components.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Set Filter
open scoped Topology

variable {n : ℕ} {S T : Set (Vec n)} {P Q : Spec n}

theorem vanishingIdeal_locus (P : Spec n) : vanishingIdeal ℂ (locus P) = P.asIdeal :=
  IsPrime.vanishingIdeal_zeroLocus P.asIdeal

theorem mem_prime_iff (P : Spec n) (p : Pol n) :
    p ∈ P.asIdeal ↔ ∀ x ∈ locus P, eval x p = 0 := by
  rw [← vanishingIdeal_locus P]
  rfl

theorem locus_subset_iff : locus P ⊆ locus Q ↔ Q ≤ P :=
  ⟨fun h p hp => (mem_prime_iff P p).mpr fun _ hx => h hx p hp,
    fun h _ hx p hp => hx p (h hp)⟩

theorem exists_eval_ne (P : Spec n) {p : Pol n} (hp : p ∉ P.asIdeal) :
    ∃ x ∈ locus P, eval x p ≠ 0 := by
  by_contra! h
  exact hp ((mem_prime_iff P p).mpr h)

theorem locus_nonempty (P : Spec n) : (locus P).Nonempty :=
  let ⟨x, hx, _⟩ := exists_eval_ne P P.isPrime.one_notMem
  ⟨x, hx⟩

theorem locus_subset_zeroSet_iff (hS : AffineZeroSet S) :
    locus P ⊆ S ↔ vanishingIdeal ℂ S ≤ P.asIdeal := by
  refine ⟨fun h p hp => (mem_prime_iff P p).mpr fun x hx => hp x (h hx), fun h x hx => ?_⟩
  by_contra hn
  obtain ⟨p, hp, he⟩ := hS x hn
  exact hp (hx p (h he))

/-- The primes defining irreducible components of the affine
Zariski closure. -/
def components (S : Set (Vec n)) : Set (Spec n) :=
  {P | P.asIdeal ∈ (vanishingIdeal ℂ S).minimalPrimes}

theorem finite_components (S : Set (Vec n)) : (components S).Finite :=
  ((vanishingIdeal ℂ S).finite_minimalPrimes_of_isNoetherianRing _).preimage
    (fun _ _ _ _ h => PrimeSpectrum.ext h)

theorem mem_components_iff (hS : AffineZeroSet S) :
    P ∈ components S ↔ locus P ⊆ S ∧ ∀ Q : Spec n, locus Q ⊆ S → Q ≤ P → P ≤ Q := by
  constructor
  · intro h
    exact ⟨(locus_subset_zeroSet_iff hS).mpr h.1.2,
      fun Q hQ hle => h.2 ⟨Q.isPrime, (locus_subset_zeroSet_iff hS).mp hQ⟩ hle⟩
  · rintro ⟨hP, h⟩
    refine ⟨⟨P.isPrime, (locus_subset_zeroSet_iff hS).mp hP⟩, ?_⟩
    intro I hi hle
    exact h ⟨I, hi.1⟩ ((locus_subset_zeroSet_iff hS).mpr hi.2) hle

theorem components_incomparable (hP : P ∈ components S) (hQ : Q ∈ components S) (hne : P ≠ Q) :
    ¬ P.asIdeal ≤ Q.asIdeal :=
  fun hle => hne (le_antisymm hle (hQ.2 hP.1 hle))

theorem exists_component_of_subset (hS : AffineZeroSet S) (hP : locus P ⊆ S) :
    ∃ Q ∈ components S, Q ≤ P := by
  obtain ⟨I, hi, hle⟩ := Ideal.exists_minimalPrimes_le ((locus_subset_zeroSet_iff hS).mp hP)
  exact ⟨⟨I, hi.1.1⟩, hi, hle⟩

theorem exists_component_of_mem {x : Vec n} (hx : x ∈ S) :
    ∃ Q ∈ components S, x ∈ locus Q := by
  have hle : vanishingIdeal ℂ S ≤ RingHom.ker (eval x) := fun _ hp => hp x hx
  haveI := RingHom.ker_isPrime (eval x)
  obtain ⟨I, hi, h⟩ := Ideal.exists_minimalPrimes_le hle
  exact ⟨⟨I, hi.1.1⟩, hi, fun _ hp => h hp⟩

theorem component_of_subset (hS : AffineZeroSet S) (hT : AffineZeroSet T) (hle : T ⊆ S)
    (hP : P ∈ components S) (hp : locus P ⊆ T) : P ∈ components T :=
  (mem_components_iff hT).mpr ⟨hp, fun Q hQ => ((mem_components_iff hS).mp hP).2 Q (hQ.trans hle)⟩

theorem component_separator (hP : P ∈ components S) :
    ∃ p ∉ P.asIdeal, ∀ x ∈ S, eval x p ≠ 0 → x ∈ locus P := by
  classical
  let C := ((finite_components S).toFinset).erase P
  have h (Q : C) : ∃ p ∈ Q.val.asIdeal, p ∉ P.asIdeal := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp Q.property
    exact not_subset.mp (components_incomparable ((finite_components S).mem_toFinset.mp hm) hP hne)
  choose p hp hn using h
  have hne : (∏ Q : C, p Q) ∉ P.asIdeal := by
    intro h
    obtain ⟨Q, _, hQ⟩ := P.isPrime.prod_mem_iff.mp h
    exact hn Q hQ
  refine ⟨∏ Q : C, p Q, hne, fun x hx h => ?_⟩
  obtain ⟨Q, hQ, hxQ⟩ := exists_component_of_mem hx
  by_cases he : Q = P
  · exact he ▸ hxQ
  let R : C := ⟨Q, Finset.mem_erase.mpr ⟨he, (finite_components S).mem_toFinset.mpr hQ⟩⟩
  rw [map_prod] at h
  exact (h (Finset.prod_eq_zero (Finset.mem_univ R) (hxQ _ (hp R)))).elim

end ZilberPink.PrimeChart
