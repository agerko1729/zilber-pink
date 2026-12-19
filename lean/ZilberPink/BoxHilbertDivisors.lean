import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Simultaneous specialization of monic divisors

The coefficient homomorphisms may have varying target fields. Preserving
monic irreducibles ensures that every specialized monic divisor comes from
one of finitely many polynomials over the original ring.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Filter
variable {R : Type} [CommRing R] [IsDomain R]

theorem monic_factor {p : Polynomial R} (hp : p.Monic) (hn : p ≠ 1) :
    ∃ q : Polynomial R, q.Monic ∧ Irreducible q ∧ q ∣ p := by
  classical
  have h : ∃ d, ∃ q : Polynomial R, q.Monic ∧ q ≠ 1 ∧ q ∣ p ∧ q.natDegree = d :=
    ⟨_,p,hp,hn,dvd_rfl,rfl⟩
  obtain ⟨q,hq,h₁,hdiv,hdeg⟩ := Nat.find_spec h
  refine ⟨q,hq,hq.irreducible_iff_natDegree.mpr ⟨h₁,fun a b ha hb he => ?_⟩,hdiv⟩
  rcases eq_or_ne a 1 with rfl|ha'
  · exact Or.inl natDegree_one
  have hd := Nat.find_min' h ⟨a,ha,ha',(show a ∣ q from ⟨b,he.symm⟩).trans hdiv,rfl⟩
  rw [← hdeg,← he,natDegree_mul ha.ne_zero hb.ne_zero] at hd
  exact Or.inr (by omega)

structure Good {ι : Type} (l : Filter ι) {A : ι → Type} [∀ i, CommRing (A i)]
    (φ : (i : ι) → R →+* A i) : Prop where
  nonzero : ∀ x ≠ 0, ∀ᶠ i in l, φ i x ≠ 0
  irreducible : ∀ p : Polynomial R, p.Monic → Irreducible p → ∀ᶠ i in l, Irreducible (p.map (φ i))

variable {ι : Type} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)] {φ : (i : ι) → R →+* K i}

theorem Good.divisors (h : Good l φ) (f : Polynomial R) (hf : f.Monic) :
    ∃ S : Finset (Polynomial R), ∀ᶠ i in l, ∀ g : Polynomial (K i), g.Monic → g ∣ f.map (φ i) →
      ∃ q ∈ S, q.map (φ i) = g := by
  classical
  generalize hd : f.natDegree = d
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    rcases eq_or_ne f 1 with rfl|hn
    · refine ⟨{1},.of_forall fun i g hg he => ?_⟩
      rw [Polynomial.map_one] at he
      have hz := natDegree_le_of_dvd he one_ne_zero
      rw [natDegree_one] at hz
      rw [eq_one_of_monic_natDegree_zero hg (by omega)]
      exact ⟨1,by simp,by simp⟩
    obtain ⟨p,hp,hi,q,he⟩ := monic_factor hf hn
    have hq : q.Monic := hp.of_mul_monic_left (he ▸ hf)
    have hp' : p.natDegree ≠ 0 := fun h₀ => hi.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hp h₀]; exact isUnit_one)
    rw [he,natDegree_mul hp.ne_zero hq.ne_zero] at hd
    obtain ⟨S,hS⟩ := ih q.natDegree (by omega) q hq rfl
    refine ⟨S ∪ S.image (p*·),?_⟩
    filter_upwards [hS,h.irreducible p hp hi] with i hS hi g hg hg'
    let a := φ i
    obtain ⟨w,hw⟩ := hg'
    rw [he,Polynomial.map_mul] at hw
    have he' : p.map a ∣ g*w := ⟨_,hw.symm⟩
    rcases hi.prime.dvd_mul.mp he' with ⟨v,hv⟩|⟨v,hv⟩
    · have hm : v.Monic := (hp.map a).of_mul_monic_left (hv ▸ hg)
      rw [hv,mul_assoc] at hw
      obtain ⟨u,hu,hu'⟩ := hS v hm ⟨w,mul_left_cancel₀ hi.ne_zero hw⟩
      exact ⟨p*u,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩),by rw [Polynomial.map_mul,hu',← hv]⟩
    · rw [hv,mul_left_comm] at hw
      obtain ⟨u,hu,hu'⟩ := hS g hg ⟨v,mul_left_cancel₀ hi.ne_zero hw⟩
      exact ⟨u,Finset.mem_union_left _ hu,hu'⟩

end
end ZilberPink.BoxHilbert
