import ZilberPink.OBModel

/-!
# Countable conjugacy orbits of polynomial operator diagrams

The union of the classes of the conjugates is invariant. If there
are only countably many classes, the union still admits a countable
presentation by projections of polynomial equations. Specialize
in that union and transport an algebraic parameter back.
-/

namespace ZilberPink.OrbitDescent.Spread

open Set MvPolynomial

variable {I J V : Type} [Finite I] [Countable J]
    [AddCommGroup V] [Module ℂ V]

theorem algebraic_of_countable_classes
    (R : (I → ℂ) → (I → ℂ) → Prop) (he : Equivalence R)
    (hc : ∀ (σ : ArithmeticAut) x y, R x y → R (σ ∘ x) (σ ∘ y))
    (x : I → ℂ) (b : J → V) (hg : Submodule.span ℂ (range b) = ⊤)
    (F : ArithmeticAut → (I → ℂ) → V → Prop)
    (hr : ∀ (σ : ArithmeticAut) y, R (σ ∘ x) y ↔ ∃ v, F σ y v)
    (hp : ∀ (σ : ArithmeticAut) (s : Finset J), Equational (fun y : I ⊕ ↥s → ℂ =>
      F σ (y ∘ Sum.inl) (combine (fun j : s => b j.val) (y ∘ Sum.inr))))
    (hf : (range (fun σ : ArithmeticAut => {y | R (σ ∘ x) y})).Countable) :
    ∃ y, R x y ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  classical
  let S := range (fun σ : ArithmeticAut => {y | R (σ ∘ x) y})
  letI : Countable S := hf.to_subtype
  choose τ hτ using (show ∀ c : S, ∃ σ : ArithmeticAut, {y | R (σ ∘ x) y} = c.val from
    fun c => c.property)
  let B := S × Finset J
  let u := fun k : B => (Sum.inl : I → I ⊕ ↥k.2)
  choose E hE using (fun k : B => hp (τ k.1) k.2)
  let d := fun k : B => (1 : MvPolynomial (I ⊕ ↥k.2) ℂ)
  have hm (y : I → ℂ) : y ∈ projected u E d ↔ ∃ σ : ArithmeticAut, R (σ ∘ x) y := by
    constructor
    · rintro ⟨k, z, ⟨hz, _⟩, rfl⟩
      exact ⟨τ k.1, (hr _ _).mpr ⟨_, (hE k z).mp hz⟩⟩
    rintro ⟨σ, hy⟩
    let c : S := ⟨{y | R (σ ∘ x) y}, σ, rfl⟩
    have hy' : y ∈ {y | R (τ c ∘ x) y} := by rw [hτ]; exact hy
    obtain ⟨v, hv⟩ := (hr _ y).mp hy'
    obtain ⟨s, a, ha⟩ := exists_combine (show v ∈ Submodule.span ℂ (range b) by rw [hg]; trivial)
    refine ⟨(c,s), Sum.elim y a, ⟨(hE (c,s) _).mpr ?_, ?_⟩, rfl⟩
    · change F (τ c) y (combine (fun j : s => b j.val) a)
      rwa [ha]
    simp only [d, map_one, ne_eq, one_ne_zero, not_false_eq_true]
  have hs : Stable (projected u E d) := by
    intro σ y hy
    obtain ⟨ρ, hρ⟩ := (hm y).mp hy
    exact (hm _).mpr ⟨ρ.trans σ, hc σ _ _ hρ⟩
  have hn : (projected u E d).Nonempty := ⟨x, (hm _).mpr ⟨1, he.refl x⟩⟩
  obtain ⟨y, hy, ha⟩ := projected_algebraic u E d hs hn
  obtain ⟨σ, hσ⟩ := (hm y).mp hy
  have hx : σ.symm ∘ (σ ∘ x) = x := funext fun i => σ.symm_apply_apply (x i)
  have hh : σ.symm ∘ y = y := funext fun i => ArithmeticAut.fix σ.symm (ha i)
  exact ⟨y, by simpa only [hx, hh] using hc σ.symm _ _ hσ, ha⟩

namespace System

variable {L K : Type} (G : Subalgebra ℂ (Module.End ℂ V)) (Y : (I → ℂ) → System V L K)

theorem countable_classes_iff_model (hy : PolynomialSystem Y) (A : ∀ σ, Conjugation G Y σ)
    (b : J → G × G) (hb : Submodule.span ℂ (range b) = ⊤) (x : I → ℂ) :
    (range (fun σ : ArithmeticAut => {y | Equivalent G (Y (σ ∘ x)) (Y y)})).Countable ↔
      ∃ y, Equivalent G (Y x) (Y y) ∧ ∀ i, IsAlgebraic ℚ (y i) := by
  let R := fun x y => Equivalent G (Y x) (Y y)
  have he : Equivalence R :=
    ⟨fun _ => (equivalent_equivalence G).refl _, fun h => (equivalent_equivalence G).symm h,
      fun h k => (equivalent_equivalence G).trans h k⟩
  constructor
  · intro hf
    let F := fun (σ : ArithmeticAut) y (p : G × G) => Compatible (Y (σ ∘ x)) (Y y) p.1.val p.2.val
    refine algebraic_of_countable_classes R he (fun σ _ _ h => (A σ).respects h) x b hb F
      (fun _ _ => Iff.rfl) ?_ hf
    intro σ s
    exact hy.gauges G (Y (σ ∘ x)) Sum.inl (combine_family (fun j : s => b j.val) Sum.inr)
  intro hm
  have h := (invariant_iff_model G Y hy A b hb x).mpr hm
  refine (countable_singleton {y | R x y}).mono ?_
  rintro _ ⟨σ, rfl⟩
  exact mem_singleton_iff.mpr (Set.ext fun y =>
    ⟨fun k => he.trans (h σ) k, fun k => he.trans (he.symm (h σ)) k⟩)

end System
end ZilberPink.OrbitDescent.Spread
