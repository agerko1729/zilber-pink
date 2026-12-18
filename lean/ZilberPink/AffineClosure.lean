import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import ZilberPink.AffineDensity
import ZilberPink.ConeHypersurface

/-!
# Classical closure of a locally closed algebraic set

Decompose the vanishing ideal using its finitely many minimal
primes. Every prime locus that meets the open condition lies
in the classical closure, by density of principal opens.
-/

namespace ZilberPink.Coordinates

open MvPolynomial Set Filter
open scoped Topology

/-- Each point outside the set can be separated by one polynomial. -/
def AffineZeroSet {n : ℕ} (S : Set (Vec n)) : Prop :=
  ∀ x ∉ S, ∃ p : MvPolynomial (Fin n) ℂ, eval x p ≠ 0 ∧ ∀ y ∈ S, eval y p = 0

namespace AffineZeroSet

variable {n d : ℕ} {S T : Set (Vec n)}

theorem locus (P : PrimeChart.Spec n) : AffineZeroSet (PrimeChart.locus P) := by
  intro x hx
  change ¬ ∀ p ∈ P.asIdeal, eval x p = 0 at hx
  push Not at hx
  obtain ⟨p, hp, hn⟩ := hx
  exact ⟨p, hn, fun _ hy => hy p hp⟩

theorem origin : AffineZeroSet ({0} : Set (Vec n)) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact ⟨X i, by simpa using hi, by simp⟩

theorem preimage (h : AffineZeroSet S) (L : Vec d →ₗ[ℂ] Vec n) :
    AffineZeroSet (L ⁻¹' S) := by
  intro x hx
  obtain ⟨p, hp, hz⟩ := h (L x) hx
  obtain ⟨q, he⟩ := Cone.linear_pullback L p
  exact ⟨q, (he x).trans_ne hp, fun y hy => (he y).trans (hz _ hy)⟩

theorem inter (h : AffineZeroSet S) (h' : AffineZeroSet T) : AffineZeroSet (S ∩ T) := by
  intro x hx
  by_cases hh : x ∈ S
  · obtain ⟨p, hp, hz⟩ := h' x (fun ht => hx ⟨hh, ht⟩)
    exact ⟨p, hp, fun y hy => hz y hy.2⟩
  obtain ⟨p, hp, hz⟩ := h x hh
  exact ⟨p, hp, fun y hy => hz y hy.1⟩

theorem iUnion {I : Type*} [Finite I] {S : I → Set (Vec n)}
    (h : ∀ i, AffineZeroSet (S i)) : AffineZeroSet (⋃ i, S i) := by
  classical
  letI := Fintype.ofFinite I
  intro x hx
  choose p hp hz using fun i => h i x (fun h' => hx (mem_iUnion.mpr ⟨i, h'⟩))
  refine ⟨∏ i, p i, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i y hi)

theorem isClosed (h : AffineZeroSet S) : IsClosed S := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨p, hp, hz⟩ := h x hx
  filter_upwards [p.continuous_eval.continuousAt.eventually_ne hp] with y hy h'
  exact hy (hz y h')

/-- The Euclidean closure of a difference of affine polynomial
zero sets is again an affine polynomial zero set. -/
theorem closure_diff (hS : AffineZeroSet S) (hT : AffineZeroSet T) :
    AffineZeroSet (closure (S \ T)) := by
  let I := ⨅ x ∈ S, RingHom.ker (eval x)
  have hI (p : MvPolynomial (Fin n) ℂ) : p ∈ I ↔ ∀ x ∈ S, eval x p = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing _
  let P (J : I.minimalPrimes) : PrimeChart.Spec n := ⟨J.val, J.property.1.1⟩
  let B := {J : I.minimalPrimes | ¬ PrimeChart.locus (P J) ⊆ T}
  have hsub (J : I.minimalPrimes) : PrimeChart.locus (P J) ⊆ S := by
    intro x hx
    by_contra hn
    obtain ⟨p, hp, hz⟩ := hS x hn
    exact hp (hx p (J.property.1.2 ((hI p).mpr hz)))
  let U := ⋃ J : B, PrimeChart.locus (P J)
  haveI : Finite I.minimalPrimes := hfin.to_subtype
  have hU : AffineZeroSet U := iUnion fun J : B => locus (P J)
  have he : closure (S \ T) = U := by
    refine Subset.antisymm (closure_minimal ?_ hU.isClosed) ?_
    · rintro x ⟨hx, hn⟩
      have hle : I ≤ RingHom.ker (eval x) := fun p hp => (hI p).mp hp x hx
      haveI := RingHom.ker_isPrime (eval x)
      obtain ⟨J, hJ, hj⟩ := Ideal.exists_minimalPrimes_le hle
      have hm : x ∈ PrimeChart.locus (P ⟨J, hJ⟩) := fun _ h => hj h
      exact mem_iUnion.mpr ⟨⟨⟨J, hJ⟩, fun h => hn (h hm)⟩, hm⟩
    · intro x hx
      obtain ⟨J, hx⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hn⟩ := not_subset.mp J.property
      obtain ⟨p, hp, hz⟩ := hT y hn
      have hne : p ∉ (P J).asIdeal := fun h => hp (hy p h)
      exact mem_closure_iff_frequently.mpr
        ((PrimeChart.frequently_mem_locus_ne (P J) hx hne).mono
          fun z h => ⟨hsub J h.1, fun ht => h.2 (hz z ht)⟩)
  rwa [he]

end AffineZeroSet
end ZilberPink.Coordinates
