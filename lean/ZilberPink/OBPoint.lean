import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Systems of polynomial identities
-/

/-!
## Polynomial dependence in a possibly infinite-dimensional target

For example, a coefficient can be a whole regular function
on an affine chart. Scalar variables parametrize a finite
ansatz for the coefficients. Fixed linear operations such
as differentiation along the base preserve this dependence.
-/

namespace ZilberPink.OrbitDescent.Spread

open MvPolynomial

variable {I V W Z : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

inductive PolynomialFamily : ((I → ℂ) → V) → Prop
  | fixed (v : V) : PolynomialFamily (fun _ => v)
  | add {f g} : PolynomialFamily f → PolynomialFamily g → PolynomialFamily (fun x => f x + g x)
  | scale (p : MvPolynomial I ℂ) {f} : PolynomialFamily f → PolynomialFamily (fun x => eval x p • f x)

namespace PolynomialFamily

variable {f g : (I → ℂ) → V}

theorem linear (F : V →ₗ[ℂ] W) (h : PolynomialFamily f) :
    PolynomialFamily (fun x => F (f x)) := by
  induction h with
  | fixed v => exact fixed (F v)
  | add _ _ ha hb => simpa only [map_add] using ha.add hb
  | scale p _ ha => simpa only [map_smul] using scale p ha

theorem sub (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun x => f x - g x) := by
  simpa only [map_neg, map_one, neg_one_smul, sub_eq_add_neg] using
    hf.add (scale (-1) hg)

theorem bilinear (F : V →ₗ[ℂ] W →ₗ[ℂ] Z) {q : (I → ℂ) → W}
    (hf : PolynomialFamily f) (hq : PolynomialFamily q) :
    PolynomialFamily (fun x => F (f x) (q x)) := by
  induction hf with
  | fixed v => exact hq.linear (F v)
  | add _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using ha.add hb
  | scale p _ ha => simpa only [map_smul, LinearMap.smul_apply] using scale p ha

theorem dual (h : PolynomialFamily f) (a : Module.Dual ℂ V) :
    ∃ p : MvPolynomial I ℂ, ∀ x, eval x p = a (f x) := by
  induction h with
  | fixed v => exact ⟨C (a v), fun _ => eval_C _⟩
  | add _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, fun x => by rw [map_add, hp, hq, map_add]⟩
  | scale p _ ha =>
    obtain ⟨q, hq⟩ := ha
    exact ⟨p * q, fun x => by rw [map_mul, hq, map_smul, smul_eq_mul]⟩

theorem equations (h : PolynomialFamily f) :
    ∃ S : Set (MvPolynomial I ℂ), ∀ x, (∀ p ∈ S, eval x p = 0) ↔ f x = 0 := by
  choose p hp using h.dual
  refine ⟨Set.range p, fun x => ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ (f x)]
  exact ⟨fun hh a => (hp a x).symm.trans (hh _ (Set.mem_range_self a)),
    fun hh _ ⟨a, ha⟩ => ha ▸ (hp a x).trans (hh a)⟩

end PolynomialFamily

end ZilberPink.OrbitDescent.Spread

/-!
## Varying finitely many coefficients in a fixed generating set
-/

namespace ZilberPink.OrbitDescent.Spread

open MvPolynomial

variable {I J V : Type} [AddCommGroup V] [Module ℂ V]

theorem PolynomialFamily.sum (s : Finset J) (f : J → (I → ℂ) → V)
    (h : ∀ j, PolynomialFamily (f j)) : PolynomialFamily (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .fixed 0
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

noncomputable def combine [Fintype J] (a : J → V) (x : J → ℂ) : V := ∑ j, x j • a j

theorem combine_family [Fintype J] (a : J → V) (u : J → I) :
    PolynomialFamily (fun x => combine a (x ∘ u)) := by
  refine PolynomialFamily.sum Finset.univ (fun j x => x (u j) • a j) fun j => ?_
  simpa only [eval_X] using PolynomialFamily.scale (X (R := ℂ) (u j)) (.fixed (a j))

theorem exists_combine {a : J → V} {v : V} (h : v ∈ Submodule.span ℂ (Set.range a)) :
    ∃ (s : Finset J) (x : s → ℂ), combine (fun j : s => a j.val) x = v := by
  classical
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨x.support, fun j => x j.val, ?_⟩
  change (∑ j : x.support, x j.val • a j.val) = v
  exact (Finset.sum_coe_sort x.support (fun j => x j • a j)).trans hx

end ZilberPink.OrbitDescent.Spread

/-! ## Application and renaming of polynomial families -/

namespace ZilberPink.OrbitDescent.Spread

open Set MvPolynomial

variable {I J V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Equational (P : (I → ℂ) → Prop) : Prop :=
  ∃ S : Set (MvPolynomial I ℂ), ∀ x, (∀ p ∈ S, eval x p = 0) ↔ P x

theorem Equational.eq {f g : (I → ℂ) → V} (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    Equational (fun x => f x = g x) := by
  obtain ⟨S, h⟩ := (hf.sub hg).equations
  exact ⟨S, fun x => (h x).trans sub_eq_zero⟩

theorem Equational.all {P : J → (I → ℂ) → Prop} (h : ∀ j, Equational (P j)) :
    Equational (fun x => ∀ j, P j x) := by
  choose S hS using h
  refine ⟨⋃ j, S j, fun x => ⟨fun hx j => (hS j x).mp fun p hp => hx p (mem_iUnion_of_mem j hp), ?_⟩⟩
  intro hx p hp
  obtain ⟨j, hj⟩ := mem_iUnion.mp hp
  exact (hS j x).mpr (hx j) p hj

theorem Equational.and {P Q : (I → ℂ) → Prop} (hP : Equational P) (hQ : Equational Q) :
    Equational (fun x => P x ∧ Q x) := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨T, hT⟩ := hQ
  refine ⟨S ∪ T, fun x => ?_⟩
  change _ ↔ P x ∧ Q x
  rw [← hS, ← hT]
  exact ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem PolynomialFamily.apply {f : (I → ℂ) → V →ₗ[ℂ] W} {g : (I → ℂ) → V}
    (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun x => f x (g x)) :=
  hf.bilinear LinearMap.id hg

theorem PolynomialFamily.rename {f : (I → ℂ) → V} (hf : PolynomialFamily f) (u : I → J) :
    PolynomialFamily (fun x => f (x ∘ u)) := by
  induction hf with
  | fixed v => exact .fixed v
  | add _ _ ha hb => exact ha.add hb
  | scale p _ ha => simpa only [eval_rename] using PolynomialFamily.scale (MvPolynomial.rename u p) ha

end ZilberPink.OrbitDescent.Spread
