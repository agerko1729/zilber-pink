import ZilberPink.OBLinear

/-!
# Systems of polynomial identities
-/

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
