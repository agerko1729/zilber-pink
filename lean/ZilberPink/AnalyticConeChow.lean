import ZilberPink.ConeEquations
import ZilberPink.ConeReduction
import ZilberPink.ConeResidual
import ZilberPink.ThinCone

/-!
# Chow's theorem for analytic cones

A cone in finite-dimensional complex coordinate space, locally given
by holomorphic equations off the vertex, is a polynomial zero set.
Project from an exterior direction and separate the residual points
after accounting for the generic fiber polynomial.
-/

namespace ZilberPink.Coordinates

open Set

/-- An analytic cone is algebraic. Local analytic equations are
required only away from the vertex. -/
theorem AnalyticCone.algebraic {n : ℕ} {S : Set (Vec n)} (h : AnalyticCone S) :
    AlgebraicCone S := by
  induction n with
  | zero => exact h.algebraic_of_rank_zero
  | succ d ih =>
    by_cases hd : 0 < d
    swap
    · have : d = 0 := by omega
      subst d
      exact h.algebraic_of_rank_one
    by_cases hs : S = univ
    · rw [hs]
      exact AlgebraicCone.univ
    obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
      by_contra! hy
      exact hs (eq_univ_of_forall hy)
    obtain ⟨e, he⟩ := Weierstrass.coordinates_of_direction
      (show w ≠ 0 from fun hz => hw (hz.symm ▸ h.zero_mem))
    have he₁ : e (0, 1) ∉ S := by simpa only [he, one_smul] using hw
    obtain ⟨p, N, _, hp, hsub, hsmul, hc, hint⟩ := h.exists_residual hd e he₁
    obtain ⟨q, m, hq, hscale, hval⟩ := Cone.exists_polynomial_of_constructible hsmul hc hint
    exact h.algebraic_of_residual hd
      (fun T hT k hk => ih (hT.analytic_projection k hk))
      (fun T hT k hk hf => hT.containsHypersurface_of_full hd k hk hf)
      e he₁ hp hsub hq hscale hval

/-- An analytic cone admits a finite system of homogeneous equations
of positive degree over the complex numbers. -/
theorem AnalyticCone.exists_homogeneous_equations {n : ℕ} {S : Set (Vec n)} (h : AnalyticCone S) :
    ∃ F : Finset (MvPolynomial (Fin n) ℂ),
      (∀ p ∈ F, p ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) ∧
      S = {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} :=
  h.algebraic.exists_homogeneous_equations h.zero_mem

end ZilberPink.Coordinates
