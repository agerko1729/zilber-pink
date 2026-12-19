import ZilberPink.OrbitSpecialization
import ZilberPink.ArithmeticModel
import ZilberPink.FiniteProjection

/-!
# Algebraic equations separating invariant affine sets

Each equation on an invariant set lies, on its own support,
in the complex span of equations over the algebraic numbers.
-/

namespace ZilberPink.PrimeChart.ArithmeticProjection

open Coordinates Coordinates.ProjectiveModel MvPolynomial Set

variable {n d : ℕ}

def Invariant (S : Set (Vec n)) : Prop := ∀ (σ : ArithmeticAut) x, x ∈ S → σ ∘ x ∈ S

def Algebraic (p : Pol n) : Prop := ∀ e, IsAlgebraic ℚ (p.coeff e)

/-- Equations of an affine locus with exponents in a given finite set. -/
noncomputable def equationsOn (S : Finset (Fin n →₀ ℕ)) (Z : Set (Vec n)) :
    Submodule ℂ (S → ℂ) where
  carrier := {u | ∀ v ∈ Z, eval v (formOn S u) = 0}
  zero_mem' v _ := by simp
  add_mem' hu hw v hv := by rw [map_add, map_add, hu v hv, hw v hv, add_zero]
  smul_mem' c u hu v hv := by rw [map_smul, smul_eval, hu v hv, mul_zero]

private theorem invariant_space {Z : Set (Vec n)} (hZ : Invariant Z) (S : Finset (Fin n →₀ ℕ)) (σ : ArithmeticAut) :
    let U := equationsOn S Z
    (fun u : S → ℂ => σ ∘ u) '' (U : Set (S → ℂ)) = U := by
  let U := equationsOn S Z
  have hm (ρ : ArithmeticAut) (u : S → ℂ) (hu : u ∈ U) : ρ ∘ u ∈ U := by
    intro y hy
    have he : MvPolynomial.map ρ.toRingHom (formOn S u) = formOn S (ρ ∘ u) := by
      change MvPolynomial.map ρ.toRingHom (∑ e : S, monomial e.val (u e)) = _
      rw [map_sum]
      simp only [map_monomial]
      rfl
    have hw : ρ.toRingHom ∘ (ρ.symm ∘ y) = y := funext fun i => ρ.apply_symm_apply (y i)
    rw [← he,← hw,← MvPolynomial.map_eval,hu _ (hZ ρ.symm y hy),map_zero]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact hm σ u hu
  · exact fun u hu => ⟨σ.symm ∘ u,hm σ.symm u hu,funext fun i => σ.apply_symm_apply (u i)⟩

theorem Invariant.separator {Z : Set (Vec n)} (hZ : Invariant Z) {f : Pol n}
    (hf : ∀ y ∈ Z, eval y f = 0) {x : Vec n} (hx : eval x f ≠ 0) :
    ∃ p : Pol n, Algebraic p ∧ (∀ y ∈ Z, eval y p = 0) ∧ eval x p ≠ 0 := by
  by_contra! he
  let S := f.support
  let U := equationsOn S Z
  have hU := span_algebraic_of_finite_orbit U ((finite_singleton (U : Set (S → ℂ))).subset
    (by rintro _ ⟨σ,rfl⟩; exact invariant_space hZ S σ))
  have hle : U ≤ equationsOn S {x} := by
    rw [← hU,Submodule.span_le]
    rintro u ⟨hu,ha⟩ _ rfl
    exact he _ (algebraic_formOn ha) hu
  let u := fun e : S => f.coeff e.val
  have hu : formOn S u = f := formOn_coeff f
  rw [← hu] at hf hx
  exact hx (hle hf _ (mem_singleton x))

theorem Invariant.nonzero_equation {Z : Set (Vec n)} (hZ : Invariant Z) {f : Pol n} (hn : f ≠ 0)
    (hf : ∀ y ∈ Z, eval y f = 0) : ∃ p : Pol n, Algebraic p ∧ p ≠ 0 ∧ ∀ y ∈ Z, eval y p = 0 := by
  obtain ⟨x,hx⟩ := (frequently_eval_ne hn 0).exists
  obtain ⟨p,ha,hp,he⟩ := hZ.separator hf hx
  exact ⟨p,ha,fun h => he (by rw [h,map_zero]),hp⟩

noncomputable def values (q : Fin d → Pol n) (v : Vec n) : Vec d := fun i => eval v (q i)

theorem values_arithmetic {q : Fin d → Pol n} (hq : ∀ i, Algebraic (q i)) (σ : ArithmeticAut) (x : Vec n) :
    values q (σ ∘ x) = σ ∘ values q x := funext fun i => eval_arithmetic σ x (hq i)

theorem Invariant.image_values {Z : Set (Vec n)} (hZ : Invariant Z) {q : Fin d → Pol n} (hq : ∀ i, Algebraic (q i)) :
    Invariant (values q '' Z) := by
  rintro σ _ ⟨x,hx,rfl⟩
  exact ⟨σ ∘ x,hZ σ _ hx,values_arithmetic hq σ x⟩

end ZilberPink.PrimeChart.ArithmeticProjection
