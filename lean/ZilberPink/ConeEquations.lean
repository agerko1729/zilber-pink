import Mathlib.RingTheory.Polynomial.Basic
import ZilberPink.AnalyticCone
import ZilberPink.DistinctDegrees

/-!
# Finitely many homogeneous equations for a cone

Once polynomial equations are known to exist, restricting them
to scalar multiples gives homogeneous separators. A finite set
of these suffices by Hilbert's basis theorem.
-/

namespace ZilberPink.Coordinates.AlgebraicCone

open MvPolynomial Set

variable {n : ℕ} {S : Set (Vec n)}

private theorem homogeneous_separator (h : AlgebraicCone S) (h₀ : 0 ∈ S)
    {w : Vec n} (hw : w ∉ S) :
    ∃ (p : MvPolynomial (Fin n) ℂ) (d : ℕ), 0 < d ∧ p.IsHomogeneous d ∧
      (∀ x ∈ S, eval x p = 0) ∧ eval w p ≠ 0 := by
  obtain ⟨P, he⟩ := h.1
  rw [he, mem_setOf_eq] at hw
  push Not at hw
  obtain ⟨q, hq, hne⟩ := hw
  obtain ⟨d, hd⟩ : ∃ d, eval w (homogeneousComponent d q) ≠ 0 := by
    by_contra! hn
    exact hne (by simpa using (Chow.line_eq_zero_iff q w).mpr hn 1)
  let p := homogeneousComponent d q
  have hp : p.IsHomogeneous d := homogeneousComponent_isHomogeneous d q
  have hz (x : Vec n) (hx : x ∈ S) : eval x p = 0 := by
    apply (Chow.line_eq_zero_iff q x).mp _ d
    intro c
    have hm : c • x ∈ S := by
      by_cases hc : c = 0
      · rwa [hc, zero_smul]
      exact h.2 x hx c hc
    rw [he] at hm
    exact hm q hq
  refine ⟨p, d, Nat.pos_of_ne_zero ?_, hp, hz, hd⟩
  intro hd₀
  have hv := Chow.eval_smul_of_homogeneous hp w 0
  rw [zero_smul, hd₀, pow_zero, one_mul, hz 0 h₀] at hv
  exact hd hv.symm

/-- For a cone containing the origin, use only nonzero forms
of positive degree. The list can be empty. -/
theorem exists_homogeneous_equations (h : AlgebraicCone S) (h₀ : 0 ∈ S) :
    ∃ F : Finset (MvPolynomial (Fin n) ℂ),
      (∀ p ∈ F, p ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) ∧
      S = {x | ∀ p ∈ F, eval x p = 0} := by
  let P := {p : MvPolynomial (Fin n) ℂ | (p ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) ∧
    ∀ x ∈ S, eval x p = 0}
  have hf : (Ideal.span P).FG := IsNoetherian.noetherian _
  obtain ⟨F, hF, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset P).mp hf
  refine ⟨F, fun p hp => (hF hp).1, ?_⟩
  ext x
  constructor
  · exact fun hx p hp => (hF hp).2 x hx
  intro hx
  by_contra hn
  obtain ⟨p, d, hd, hp, hz, hne⟩ := h.homogeneous_separator h₀ hn
  have hker : P ⊆ RingHom.ker (eval x) := by
    rw [← Submodule.span_le, hspan, Submodule.span_le]
    exact hx
  exact hne (hker ⟨⟨fun h => hne (by rw [h, map_zero]), d, hd, hp⟩, hz⟩)

end ZilberPink.Coordinates.AlgebraicCone
