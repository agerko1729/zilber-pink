import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constructible tests on actual complex tuples

A test is the pullback of a constructible set of primes
under the map sending a tuple to its evaluation ideal.
-/

namespace ZilberPink.AffineTest

open MvPolynomial Set Topology

variable {I J : Type}

abbrev Poly (I : Type) := MvPolynomial I ℂ
abbrev Spectrum (I : Type) := PrimeSpectrum (Poly I)

noncomputable def prime (x : I → ℂ) : Spectrum I := PrimeSpectrum.comap (eval x) ⊥

theorem mem_prime (x : I → ℂ) (p : Poly I) : p ∈ (prime x).asIdeal ↔ eval x p = 0 := Iff.rfl

def Test (S : Set (I → ℂ)) : Prop :=
  ∃ T : Set (Spectrum I), IsConstructible T ∧ ∀ x, x ∈ S ↔ prime x ∈ T

def Expression (f : (I → ℂ) → ℂ) : Prop := ∃ p : Poly I, ∀ x, f x = eval x p

theorem Expression.proj (i : I) : Expression (fun x => x i) := ⟨X i,by simp⟩

theorem Expression.const (c : ℂ) : Expression (fun _ : I → ℂ => c) := ⟨C c,by simp⟩

theorem Expression.sub {f g : (I → ℂ) → ℂ} (h : Expression f) (hg : Expression g) :
    Expression (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,by simp only [hp,hq,map_sub,implies_true]⟩

theorem Expression.polynomial {f : (I → ℂ) → J → ℂ} (h : ∀ j, Expression (fun x => f x j)) (p : Poly J) :
    Expression (fun x => eval (f x) p) := by
  choose q hq using h
  refine ⟨aeval q p,fun x => ?_⟩
  change aeval (f x) p = aeval x (bind₁ q p)
  rw [aeval_bind₁, show f x = (fun j => aeval x (q j)) from funext fun j => hq j x]

theorem Expression.sum {K : Type} [Fintype K] {f : K → (I → ℂ) → ℂ} (h : ∀ k, Expression (f k)) :
    Expression (fun x => ∑ k, f k x) := by
  choose p hp using h
  exact ⟨∑ k,p k,by simp only [map_sum,hp,implies_true]⟩

namespace Test

variable {S T : Set (I → ℂ)}

theorem compl (h : Test S) : Test Sᶜ := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨Aᶜ,hA.compl,fun x => not_congr (he x)⟩

theorem inter (h : Test S) (ht : Test T) : Test (S ∩ T) := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨B,hB,hf⟩ := ht
  exact ⟨A ∩ B,hA.inter hB,fun x => and_congr (he x) (hf x)⟩

theorem union (h : Test S) (ht : Test T) : Test (S ∪ T) := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨B,hB,hf⟩ := ht
  exact ⟨A ∪ B,hA.union hB,fun x => or_congr (he x) (hf x)⟩

theorem forall' {K : Type} [Finite K] {P : K → (I → ℂ) → Prop} (h : ∀ k, Test {x | P k x}) :
    Test {x | ∀ k, P k x} := by
  choose A hA he using h
  exact ⟨⋂ k, A k,IsConstructible.iInter hA,fun x => (forall_congr' fun k => he k x).trans mem_iInter.symm⟩

theorem exists' {K : Type} [Finite K] {P : K → (I → ℂ) → Prop} (h : ∀ k, Test {x | P k x}) :
    Test {x | ∃ k, P k x} := by
  choose A hA he using h
  exact ⟨⋃ k, A k,IsConstructible.iUnion hA,fun x => (exists_congr fun k => he k x).trans mem_iUnion.symm⟩

theorem zero (p : Poly I) : Test {x | eval x p = 0} := by
  refine ⟨((PrimeSpectrum.basicOpen p : Set (Spectrum I)))ᶜ, PrimeSpectrum.isConstructible_basicOpen.compl, ?_⟩
  intro x
  simp only [mem_setOf_eq,mem_compl_iff,SetLike.mem_coe,PrimeSpectrum.mem_basicOpen,not_not,mem_prime]

theorem eq {f g : (I → ℂ) → ℂ} (h : Expression f) (hg : Expression g) : Test {x | f x = g x} := by
  obtain ⟨p,hp⟩ := h.sub hg
  have he : {x | f x = g x} = {x | eval x p = 0} := Set.ext fun x => by
    simp only [mem_setOf_eq, ← hp, sub_eq_zero]
  rw [he]
  exact zero p

theorem tuple_eq [Finite J] {f g : (I → ℂ) → J → ℂ}
    (h : ∀ j, Expression (fun x => f x j)) (hg : ∀ j, Expression (fun x => g x j)) :
    Test {x | f x = g x} := by
  simp_rw [funext_iff]
  exact forall' fun j => eq (h j) (hg j)

theorem preimage {f : (J → ℂ) → I → ℂ} (h : Test S) (hf : ∀ i, Expression (fun x => f x i)) :
    Test (f ⁻¹' S) := by
  choose q hq using hf
  let φ := (bind₁ q).toRingHom
  have he (x : J → ℂ) : prime (f x) = PrimeSpectrum.comap φ (prime x) := by
    apply PrimeSpectrum.ext
    ext p
    change aeval (f x) p = 0 ↔ aeval x (bind₁ q p) = 0
    rw [aeval_bind₁, show f x = (fun j => aeval x (q j)) from funext fun j => hq j x]
  obtain ⟨A,hA,hA'⟩ := h
  obtain ⟨B,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hA
  refine ⟨(B.map φ).toSet,(B.map φ).isConstructible_toSet,fun x => ?_⟩
  rw [PrimeSpectrum.ConstructibleSetData.toSet_map,mem_preimage,mem_preimage,← he]
  exact hA' _

end Test
end ZilberPink.AffineTest
