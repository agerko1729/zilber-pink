import ZilberPink.OBPoint
import ZilberPink.OCFamily
import ZilberPink.OBSystem
import ZilberPink.OBConjugate

/-!
# Specialization of an operator diagram

The change of coordinates and its inverse are taken
from a countably generated vector space of allowed maps.
Each ordered pair of these maps has finite support in
a spanning family, but their supports may vary with the
arithmetic automorphism.
-/

/-!
## Specializing isomorphism equations

The unknown change of coordinates can belong to a
countably generated complex vector space. There is
no uniform degree bound on that change of coordinates.
-/

namespace ZilberPink.OrbitDescent.Spread

open Set MvPolynomial

variable {I J V : Type} [AddCommGroup V] [Module ℂ V]

def admissible (F : (I → ℂ) → V → Prop) : Set (I → ℂ) := {x | ∃ v, F x v}

theorem algebraic_of_equations [Finite I] [Countable J] (b : J → V)
    (hg : Submodule.span ℂ (range b) = ⊤) (F : (I → ℂ) → V → Prop)
    (hp : ∀ s : Finset J, Equational (fun x : I ⊕ ↥s → ℂ =>
      F (x ∘ Sum.inl) (combine (fun j : s => b j.val) (x ∘ Sum.inr))))
    (hs : Stable (admissible F)) (hn : (admissible F).Nonempty) :
    ∃ x ∈ admissible F, ∀ i, IsAlgebraic ℚ (x i) := by
  classical
  choose E hE using hp
  let u := fun s : Finset J => (Sum.inl : I → I ⊕ ↥s)
  let d := fun s : Finset J => (1 : MvPolynomial (I ⊕ ↥s) ℂ)
  have he : projected u E d = admissible F := by
    ext x
    constructor
    · rintro ⟨s, y, ⟨hy, _⟩, rfl⟩
      exact ⟨_, (hE s y).mp hy⟩
    rintro ⟨v, hv⟩
    have hm : v ∈ Submodule.span ℂ (range b) := by rw [hg]; trivial
    obtain ⟨s, y, hy⟩ := exists_combine hm
    refine ⟨s, Sum.elim x y, ⟨(hE s _).mpr ?_, ?_⟩, rfl⟩
    · change F x (combine (fun j : s => b j.val) y)
      rwa [hy]
    simp only [d, map_one, ne_eq, one_ne_zero, not_false_eq_true]
  rw [← he] at hs hn ⊢
  exact projected_algebraic u E d hs hn

end ZilberPink.OrbitDescent.Spread

/-!
## From invariance of an isomorphism class to algebraic parameters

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

/-!
## Polynomial identities defining the horizontal and tensor conditions
-/

namespace ZilberPink.OrbitDescent.Spread.System

variable {I J V L K : Type} [AddCommGroup V] [Module ℂ V]
    {Y : (I → ℂ) → System V L K}

structure PolynomialSystem (Y : (I → ℂ) → System V L K) : Prop where
  unary : ∀ i, PolynomialFamily (fun x => (Y x).unary i)
  binary : ∀ i, PolynomialFamily (fun x => (Y x).binary i)

theorem PolynomialSystem.equations (hy : PolynomialSystem Y) (X : System V L K) (u : I → J)
    {f g : (J → ℂ) → V →ₗ[ℂ] V} (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    Equational (fun x => Compatible X (Y (x ∘ u)) (f x) (g x)) := by
  refine Equational.and (Equational.all fun v => ?_) (Equational.and (Equational.all fun v => ?_)
    (Equational.and (Equational.all fun i => Equational.all fun v => ?_)
      (Equational.all fun i => Equational.all fun v => Equational.all fun w => ?_)))
  · exact Equational.eq (hg.apply (hf.apply (.fixed v))) (.fixed v)
  · exact Equational.eq (hf.apply (hg.apply (.fixed v))) (.fixed v)
  · exact Equational.eq (hf.apply (.fixed (X.unary i v)))
      (((hy.unary i).rename u).apply (hf.apply (.fixed v)))
  · exact Equational.eq (hf.apply (.fixed (X.binary i v w)))
      ((((hy.binary i).rename u).apply (hf.apply (.fixed v))).apply (hf.apply (.fixed w)))

variable (G : Subalgebra ℂ (Module.End ℂ V))

theorem PolynomialSystem.gauges (hy : PolynomialSystem Y) (X : System V L K) (u : I → J)
    {F : (J → ℂ) → G × G} (hp : PolynomialFamily F) :
    Equational (fun x => Compatible X (Y (x ∘ u)) (F x).1.val (F x).2.val) := by
  let f : G × G →ₗ[ℂ] Module.End ℂ V := G.val.toLinearMap.comp (LinearMap.fst ℂ G G)
  let g : G × G →ₗ[ℂ] Module.End ℂ V := G.val.toLinearMap.comp (LinearMap.snd ℂ G G)
  exact hy.equations X u (hp.linear f) (hp.linear g)

end ZilberPink.OrbitDescent.Spread.System

/-! ## Invariance and existence of a model -/

namespace ZilberPink.OrbitDescent.Spread.System

variable {I J V L K : Type} [Finite I] [Countable J] [AddCommGroup V] [Module ℂ V]
    (G : Subalgebra ℂ (Module.End ℂ V)) (Y : (I → ℂ) → System V L K)

theorem invariant_iff_model (hy : PolynomialSystem Y) (A : ∀ σ, Conjugation G Y σ)
    (b : J → G × G) (hb : Submodule.span ℂ (Set.range b) = ⊤) (x : I → ℂ) :
    (∀ σ : ArithmeticAut, Equivalent G (Y x) (Y (σ ∘ x))) ↔
      ∃ y, Equivalent G (Y x) (Y y) ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  let R := fun x y => Equivalent G (Y x) (Y y)
  have eqv : Equivalence R :=
    ⟨fun _ => (equivalent_equivalence G).refl _, fun h => (equivalent_equivalence G).symm h,
      fun h k => (equivalent_equivalence G).trans h k⟩
  let F := fun y (p : G × G) => Compatible (Y x) (Y y) p.1.val p.2.val
  refine invariant_class_iff R eqv (fun σ _ _ h => (A σ).respects h) x b hb F (fun _ => Iff.rfl) ?_
  intro s
  exact hy.gauges G (Y x) Sum.inl (combine_family (fun j : s => b j.val) Sum.inr)

end ZilberPink.OrbitDescent.Spread.System
