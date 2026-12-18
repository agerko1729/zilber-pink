import ZilberPink.PointGroupWords
import ZilberPink.UniformProjection
import ZilberPink.WordGraph

/-!
# Uniform degree of equations for pure point groups

Take the largest projection bound for graphs with at most `r²`
factors. This works for all bases, including bases with transcendental
entries. Descent of the resulting equations preserves the degree.
-/

namespace ZilberPink.Coordinates

open MatrixWords

/-- A set of rational equations of degree at most `d` cutting out
the group inside GL. -/
def BoundedEquations {r : ℕ} (G : Set (Mat r)) (d : ℕ) : Prop :=
  ∃ F : Set (MvPolynomial (Fin r × Fin r) ℚ), (∀ f ∈ F, f.totalDegree ≤ d) ∧
    G = {g | g.det ≠ 0 ∧ ∀ f ∈ F,
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0}

/-- Set-theoretic defining degrees are uniformly bounded for fixed
rank and bounds on the characters of the split torus. -/
theorem pointGroup_boundedEquations (r b : ℕ) :
    ∃ d : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ), characterDegree w a ≤ b →
      ∀ B : Mat r, B.det ≠ 0 → BoundedEquations (pointGroup w a B) d := by
  classical
  choose d hd using fun n : ℕ => Elimination.uniform_projection
    (Parameters n) (Entries r) (GraphIndex n r) (max 2 (n * b))
  let D := (Finset.range (r * r + 1)).sup d
  refine ⟨D, fun w a ha B hB => ?_⟩
  obtain ⟨l, hl, he⟩ := exists_word_pointGroup w a hB
  let A : (ℂ ≃+* ℂ) → Mat r := fun σ => B.map σ
  let W := word (fun σ => splitTorus w a (A σ)) l
  let f := graphEquation w a A l
  have hf : ∀ k, (f k).totalDegree ≤ max 2 (l.length * b) := fun k =>
    (degree_graphEquation w a A l k).trans (max_le_max_left _ (Nat.mul_le_mul_left _ ha))
  have hv (p : Pol r) :
      (∀ T ∈ W, eval T p = 0) ↔
        ∀ x : Parameters l.length ⊕ Entries r → ℂ,
          (∀ i, MvPolynomial.eval x (f i) = 0) → MvPolynomial.eval (x ∘ Sum.inr) p = 0 := by
    constructor
    · exact fun h x hx => h (output x) ((mem_word_iff_graph w a A l _).mpr ⟨x, hx, rfl⟩)
    · intro h T hT
      obtain ⟨x, hx, rfl⟩ := (mem_word_iff_graph w a A l T).mp hT
      exact h x hx
  let E : Set (Pol r) := {p | p.totalDegree ≤ D ∧ ∀ T ∈ W, eval T p = 0}
  have hE : pointGroup w a B = {T | T.det ≠ 0 ∧ ∀ p ∈ E, eval T p = 0} := by
    rw [he]
    ext T
    constructor
    · exact fun h => ⟨h.1, fun p hp => h.2 p hp.2⟩
    · rintro ⟨ht, h⟩
      refine ⟨ht, fun p hp => ?_⟩
      by_contra hn
      obtain ⟨q, hq, hW, hne⟩ := hd l.length f hf p (fun ij => T ij.1 ij.2) ((hv p).mp hp) hn
      have hb : d l.length ≤ D := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      exact hne (h q ⟨hq.trans hb, (hv q).mpr hW⟩)
  exact exists_bounded_rational_matrix_equations
    (fun σ _ ht => (rational_pointGroup w a B hB).map_mem σ ht) hE (fun _ hp => hp.1)

end ZilberPink.Coordinates
