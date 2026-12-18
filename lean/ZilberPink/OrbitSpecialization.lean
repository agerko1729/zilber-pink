import ZilberPink.AlgebraicSpan
import ZilberPink.HomogeneousEquations
import ZilberPink.TupleSpecialization

/-!
# Equations on an arithmetic orbit

On each finite monomial support, the coefficient vectors of equations
vanishing on all arithmetic conjugates of a tuple are spanned by vectors
over the algebraic numbers. Thus a specialization over that field lies
in every complex algebraic set containing the orbit.
-/

namespace ZilberPink.Specialization

open Coordinates Coordinates.ProjectiveModel MvPolynomial Set

variable {n : ℕ}

private noncomputable def equationsOn (S : Finset (Fin n →₀ ℕ)) (Z : Set (Vec n)) :
    Submodule ℂ (S → ℂ) where
  carrier := {u | ∀ v ∈ Z, eval v (formOn S u) = 0}
  zero_mem' v _ := by simp
  add_mem' hu hw v hv := by rw [map_add, map_add, hu v hv, hw v hv, add_zero]
  smul_mem' c u hu v hv := by rw [map_smul, smul_eval, hu v hv, mul_zero]

private theorem orbit_invariant (v : Vec n) (S : Finset (Fin n →₀ ℕ)) (σ : ArithmeticAut) :
    let U := equationsOn S (range (fun τ : ArithmeticAut => τ ∘ v))
    (fun u : S → ℂ => σ ∘ u) '' (U : Set (S → ℂ)) = U := by
  let U := equationsOn S (range (fun τ : ArithmeticAut => τ ∘ v))
  have hm (ρ : ArithmeticAut) (u : S → ℂ) (hu : u ∈ U) : ρ ∘ u ∈ U := by
    rintro _ ⟨τ, rfl⟩
    have he : MvPolynomial.map ρ.toRingHom (formOn S u) = formOn S (ρ ∘ u) := by
      change MvPolynomial.map ρ.toRingHom (∑ e : S, monomial e.val (u e)) = _
      rw [map_sum]
      simp only [map_monomial]
      rfl
    let w := (τ.trans ρ.symm) ∘ v
    have hw : ρ.toRingHom ∘ w = τ ∘ v := funext fun i => ρ.apply_symm_apply (τ (v i))
    change eval (τ ∘ v) (formOn S (ρ ∘ u)) = 0
    rw [← he, ← hw, ← MvPolynomial.map_eval, hu w ⟨τ.trans ρ.symm, rfl⟩, map_zero]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hm σ u hu
  · exact fun u hu => ⟨σ.symm ∘ u, hm σ.symm u hu, funext fun i => σ.apply_symm_apply (u i)⟩

/-- A complex equation holding at all conjugates also holds at
every specialization over the algebraic numbers. -/
theorem eval_zero_of_conjugates {v w : Vec n} (hs : Specializes v w)
    {f : MvPolynomial (Fin n) ℂ} (hf : ∀ σ : ArithmeticAut, eval (σ ∘ v) f = 0) :
    eval w f = 0 := by
  let S := f.support
  let U := equationsOn S (range (fun σ : ArithmeticAut => σ ∘ v))
  have hU := span_algebraic_of_finite_orbit U ((finite_singleton (U : Set (S → ℂ))).subset
    (by rintro _ ⟨σ, rfl⟩; exact orbit_invariant v S σ))
  have hle : U ≤ equationsOn S {w} := by
    rw [← hU, Submodule.span_le]
    rintro u ⟨hu, ha⟩ _ rfl
    have hv : eval v (formOn S u) = 0 := hu v ⟨1, rfl⟩
    obtain ⟨g, hg⟩ := Chow.exists_algebraic_lift (algebraic_formOn ha)
    rw [← hg, eval_map] at hv ⊢
    exact hs g hv
  let u := fun e : S => f.coeff e.val
  have he : formOn S u = f := formOn_coeff f
  have hu : u ∈ U := by
    rintro _ ⟨σ, rfl⟩
    rw [he]
    exact hf σ
  rw [← he]
  exact hle hu w (mem_singleton w)

theorem mem_cone_of_conjugates {v w : Vec n} (hs : Specializes v w)
    {C : Set (Vec n)} (hC : AlgebraicCone C) (hv : ∀ σ : ArithmeticAut, σ ∘ v ∈ C) :
    w ∈ C := by
  obtain ⟨E, rfl⟩ := hC.1
  exact fun f hf => eval_zero_of_conjugates hs fun σ => hv σ f hf

end ZilberPink.Specialization
