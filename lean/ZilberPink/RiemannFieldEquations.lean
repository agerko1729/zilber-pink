import ZilberPink.AALDescent

/-!
# Equations of an invariant affine locus over the fixed field
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates.ProjectiveModel
open Coordinates PrimeChart ArithmeticProjection MvPolynomial

variable {n : ℕ} (B : Subgroup (ℂ ≃+* ℂ))

def FixedPoly (p : Pol n) : Prop := ∀ σ ∈ B, MvPolynomial.map σ.toRingHom p = p

private theorem map_form (S : Finset (Fin n →₀ ℕ)) (σ : ℂ ≃+* ℂ) (v : S → ℂ) :
    MvPolynomial.map σ.toRingHom (formOn S v) = formOn S (σ ∘ v) := by
  change MvPolynomial.map σ.toRingHom (∑ e : S, monomial e.val (v e)) = _
  rw [map_sum]
  simp only [map_monomial]
  rfl

theorem fixed_separator {Z : Set (Vec n)} (hZ : ∀ σ ∈ B, ∀ y ∈ Z, σ ∘ y ∈ Z) {f : Pol n}
    (hf : ∀ y ∈ Z, eval y f = 0) {x : Vec n} (hx : eval x f ≠ 0) :
    ∃ p : Pol n, FixedPoly B p ∧ (∀ y ∈ Z, eval y p = 0) ∧ eval x p ≠ 0 := by
  by_contra! he
  let S := f.support
  let U := equationsOn S Z
  have hU : ∀ σ ∈ B, ∀ v ∈ U, σ ∘ v ∈ U := by
    intro σ hσ v hv y hy
    have hw : σ.toRingHom ∘ (σ.symm ∘ y) = y := funext fun i => σ.apply_symm_apply (y i)
    rw [← map_form,← hw,← MvPolynomial.map_eval,hv _ (hZ σ.symm (B.inv_mem hσ) y hy),map_zero]
  have hle : U ≤ equationsOn S {x} := by
    rw [← span_subgroup_fixed U B hU,Submodule.span_le]
    rintro u ⟨hu,ha⟩ _ rfl
    exact he _ (by intro σ hσ;rw [map_form,ha σ hσ]) hu
  let v := fun e : S => f.coeff e.val
  have hv : formOn S v = f := formOn_coeff f
  rw [← hv] at hf hx
  exact hx (hle hf _ (mem_singleton x))

end
end ZilberPink.RiemannCover
