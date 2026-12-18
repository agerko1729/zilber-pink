import ZilberPink.AlgebraicSpan
import ZilberPink.ArithmeticModel
import ZilberPink.HomogeneousEquations

/-!
# Descent of projective closed sets with finite orbit

The automorphisms of the complex numbers fixing the algebraic
numbers act on a stable projective model. For a finite list of
monomials of equal degree, conjugating the coefficient vectors of
equations of a subset gives exactly the corresponding space for
its image. Finiteness of the orbit of a closed set thus gives
algebraic spanning vectors and finitely many homogeneous defining
equations with algebraic coefficients in the original coordinates.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open MvPolynomial Set

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
variable (h : M.StableOverAlgebraics) {S : Finset (Fin n →₀ ℕ)} {Z : Set X}

theorem eval_formOn_eq_zero_iff (σ : ArithmeticAut) (hs : ∀ e ∈ S, e.degree = d)
    (v : S → ℂ) (x : X) :
    eval (M.rep (h.act σ x)) (formOn S (σ ∘ v)) = 0 ↔ eval (M.rep x) (formOn S v) = 0 := by
  have hm : MvPolynomial.map σ.toRingHom (formOn S v) = formOn S (σ ∘ v) := by
    change MvPolynomial.map σ.toRingHom (∑ e : S, monomial e.val (v e)) = _
    rw [map_sum]
    simp only [map_monomial]
    rfl
  have he : eval (σ ∘ M.rep x) (formOn S (σ ∘ v)) = σ (eval (M.rep x) (formOn S v)) := by
    rw [← hm]
    exact (MvPolynomial.map_eval σ.toRingHom _ _).symm
  obtain ⟨c, hc, hx⟩ := h.act_spec σ x
  rw [hx, Chow.eval_smul_of_homogeneous (homogeneous_formOn hs _), he,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hc), map_eq_zero]

/-- The space of equations on a list of monomials transforms
coefficientwise even when representatives differ by scalars. -/
theorem image_vanishingSpace (σ : ArithmeticAut) (hs : ∀ e ∈ S, e.degree = d) (Z : Set X) :
    (fun v : S → ℂ => σ ∘ v) '' (M.vanishingSpace S Z : Set (S → ℂ)) =
      (M.vanishingSpace S (h.act σ '' Z) : Set (S → ℂ)) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩ _ ⟨x, hx, rfl⟩
    exact (h.eval_formOn_eq_zero_iff σ hs v x).mpr (hv x hx)
  · intro hu
    let v := σ.symm ∘ u
    have he : σ ∘ v = u := funext (fun e => σ.apply_symm_apply (u e))
    refine ⟨v, fun x hx => ?_, he⟩
    apply (h.eval_formOn_eq_zero_iff σ hs v x).mp
    rw [he]
    exact hu _ ⟨x, hx, rfl⟩

theorem definedOverAlgebraics_of_finite_orbit (hZ : IsClosed Z)
    (hf : (range (fun σ : ArithmeticAut => h.act σ '' Z)).Finite) :
    Chow.DefinedOverAlgebraics M.chow Z := by
  apply M.definedOverAlgebraics_of_span hZ
  intro S d hs
  apply span_algebraic_of_finite_orbit
  apply (hf.image (fun A => (M.vanishingSpace S A : Set (S → ℂ)))).subset
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, ⟨σ, rfl⟩, (h.image_vanishingSpace σ hs Z).symm⟩

/-- In the fixed projective coordinates, a closed set descends
exactly when it is invariant under the arithmetic action. -/
theorem definedOverAlgebraics_iff_invariant (hZ : IsClosed Z) :
    Chow.DefinedOverAlgebraics M.chow Z ↔ ∀ σ : ArithmeticAut, h.act σ '' Z = Z := by
  refine ⟨h.image_eq_of_definedOverAlgebraics, fun hi => h.definedOverAlgebraics_of_finite_orbit hZ ?_⟩
  apply (finite_singleton Z).subset
  rintro _ ⟨σ, rfl⟩
  exact hi σ

end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
