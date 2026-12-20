import ZilberPink.GaugeGenericTuple

/-!
# Simultaneous independence from a countable set of field conjugates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open MvPolynomial
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem section_poly (x : I → ℂ) (q : Equation (I ⊕ I)) :
    ∃ p : MvPolynomial I ℂ, ∀ y, MvPolynomial.eval y p = value (Sum.elim x y) q := by
  refine ⟨eval₂ (MvPolynomial.C.comp (algebraMap Numbers ℂ)) (Sum.elim (C ∘ x) X) q,fun y => ?_⟩
  rw [eval₂_comp_left]
  have h : (MvPolynomial.eval y).comp (C.comp (algebraMap Numbers ℂ)) = algebraMap Numbers ℂ := by ext;simp
  have k : MvPolynomial.eval y ∘ Sum.elim (C ∘ x) X = Sum.elim x y := by funext t;cases t <;> simp
  rw [h,k]
  rfl

omit [Fintype I] in
theorem section_proper (x : I → ℂ) (q : Equation (I ⊕ I))
    (h : ∃ ρ κ : ArithmeticAut, value (Sum.elim (ρ ∘ x) (κ ∘ x)) q ≠ 0) (σ : ArithmeticAut) :
    ∃ τ : ArithmeticAut, value (Sum.elim (σ ∘ x) (τ ∘ x)) q ≠ 0 := by
  obtain ⟨ρ,κ,h⟩ := h
  let η := ρ.symm.trans σ
  have he : η ∘ Sum.elim (ρ ∘ x) (κ ∘ x) = Sum.elim (σ ∘ x) ((κ.trans η) ∘ x) := by
    funext t
    cases t with
    | inl i => exact congrArg σ (ρ.symm_apply_apply (x i))
    | inr i => rfl
  refine ⟨κ.trans η,?_⟩
  rw [← he,value_act]
  exact (map_ne_zero η).mpr h

theorem independent_many {J : Type} [Countable J] (x : I → ℂ) (σ : J → ArithmeticAut) :
    ∃ τ : ArithmeticAut, ∀ j, Independent x (σ j) τ := by
  letI : Countable (Equation (I ⊕ I)) := countable_equations
  let S := {q : Equation (I ⊕ I) | ∃ ρ κ : ArithmeticAut, value (Sum.elim (ρ ∘ x) (κ ∘ x)) q ≠ 0}
  choose p hp using fun t : J × S => section_poly (σ t.1 ∘ x) t.2.val
  have h (t : J × S) : ∃ τ : ArithmeticAut, MvPolynomial.eval (τ ∘ x) (p t) ≠ 0 := by
    obtain ⟨τ,hτ⟩ := section_proper x t.2.val t.2.property (σ t.1)
    exact ⟨τ,by rwa [hp]⟩
  obtain ⟨τ,k⟩ := avoid_coefficients x p h
  refine ⟨τ,fun j q hq ρ κ => ?_⟩
  by_contra hn
  exact k (j,⟨q,ρ,κ,hn⟩) ((hp _ _).trans hq)

end GaugeDescent
end
end ZilberPink.Coordinates
