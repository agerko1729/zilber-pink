import ZilberPink.TupleSpecialization

/-!
# Relations after adjoining one coordinate

Off the zero locus of a leading coefficient, all relations of
the extended tuple are equivalent to those of the tail together
with one equation having a simple root at the original tuple.
If the coordinate is free, the tail relations alone suffice.
-/

namespace ZilberPink.Specialization

open MvPolynomial

variable {n : ℕ} {x y : Fin n → ℂ} {z w : ℂ}

theorem Specializes.transfer (h : Specializes (Fin.cons z x) (Fin.cons w y))
    (p : Polynomial (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)))
    (hp : p.eval₂ (value x) z = 0) : p.eval₂ (value y) w = 0 := by
  obtain ⟨q, rfl⟩ := (finSuccEquiv (algebraicClosure ℚ ℂ) n).surjective p
  rw [← value_cons] at hp ⊢
  exact h q hp

theorem Specializes.of_cons (h : Specializes (Fin.cons z x) (Fin.cons w y)) :
    Specializes x y := by
  intro p hp
  change value x p = 0 at hp
  change value y p = 0
  simpa only [Polynomial.eval₂_C] using h.transfer (Polynomial.C p) (by rwa [Polynomial.eval₂_C])

/-- The algebraic case gives a simple root at `(z, x)`. The same
equation describes every specialization at which the leading
coefficient remains nonzero. -/
theorem cons_relations (z : ℂ) (x : Fin n → ℂ) :
    (∀ (w : ℂ) (y : Fin n → ℂ), Specializes (Fin.cons z x) (Fin.cons w y) ↔ Specializes x y) ∨
    ∃ f : Polynomial (MvPolynomial (Fin n) (algebraicClosure ℚ ℂ)),
      f.eval₂ (value x) z = 0 ∧ value x f.leadingCoeff ≠ 0 ∧
      f.derivative.eval₂ (value x) z ≠ 0 ∧ ∀ (w : ℂ) (y : Fin n → ℂ), value y f.leadingCoeff ≠ 0 →
        (Specializes (Fin.cons z x) (Fin.cons w y) ↔ Specializes x y ∧ f.eval₂ (value y) w = 0) := by
  rcases one_step_unramified (value x) z with h | ⟨p, hp, hl, hd, h⟩
  · exact Or.inl fun w y => ⟨Specializes.of_cons, fun hy => cons_of_transfer (h (value y) hy w)⟩
  · refine Or.inr ⟨p, hp, hl, hd, fun w y hy => ?_⟩
    exact ⟨fun h' => ⟨h'.of_cons, h'.transfer p hp⟩,
      fun h' => cons_of_transfer (h (value y) h'.1 w hy h'.2)⟩

end ZilberPink.Specialization
