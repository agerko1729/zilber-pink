import ZilberPink.OBGauge

/-!
# From invariance of an isomorphism class to algebraic parameters

Finite tuples of functions can be represented by coefficients
of a fixed finite list of regular functions. The chosen
parameterization need not be one-to-one. The equations
for a change of coordinates can have arbitrarily many
values in a complex vector space.
-/

namespace ZilberPink.OrbitDescent.Spread

open Set

variable {I J V : Type} [Finite I] [Countable J]
    [AddCommGroup V] [Module ℂ V]

theorem invariant_class_iff (R : (I → ℂ) → (I → ℂ) → Prop) (he : Equivalence R)
    (hc : ∀ (σ : ArithmeticAut) x y, R x y → R (σ ∘ x) (σ ∘ y))
    (x : I → ℂ) (b : J → V) (hg : Submodule.span ℂ (range b) = ⊤)
    (F : (I → ℂ) → V → Prop) (hr : ∀ y, R x y ↔ ∃ v, F y v)
    (hp : ∀ s : Finset J, Equational (fun y : I ⊕ ↥s → ℂ =>
      F (y ∘ Sum.inl) (combine (fun j : s => b j.val) (y ∘ Sum.inr)))) :
    (∀ σ : ArithmeticAut, R x (σ ∘ x)) ↔ ∃ y, R x y ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  constructor
  · intro h
    have hs : Stable (admissible F) := fun σ y hy =>
      (hr _).mp (he.trans (h σ) (hc σ x y ((hr y).mpr hy)))
    obtain ⟨y, hy, ha⟩ := algebraic_of_equations b hg F hp hs ⟨x, (hr x).mp (he.refl x)⟩
    exact ⟨y, (hr y).mpr hy, ha⟩
  rintro ⟨y, hy, ha⟩ σ
  have h : σ ∘ y = y := funext fun i => σ.fix (ha i)
  have ht := hc σ x y hy
  rw [h] at ht
  exact he.trans hy (he.symm ht)

end ZilberPink.OrbitDescent.Spread
