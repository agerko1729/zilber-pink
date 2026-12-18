import ZilberPink.Conjecture

/-!
# Independence of the splitting basis in a fixed marking

An adapted frame can be changed arbitrarily within each Hodge summand.
Comparing different markings requires rational conjugation, a separate step.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem column_in_piece (a : Fin r → ℤ) (B : Mat r) (j : Fin r) :
    (fun i => B i j) ∈ piece a B (a j) := by
  refine ⟨Pi.single j 1, ?_, Matrix.mulVec_single_one B j⟩
  intro i hi
  have hne : i ≠ j := by
    intro heq
    subst i
    exact hi (show a j = a j from rfl)
  simp [hne]

/-- Matrix equations on the columns are equivalent to scalar action
on each Hodge space. This uses no particular basis of that space. -/
theorem column_action_iff (a : Fin r → ℤ) (B T : Mat r) (s : ℤ → ℂ) :
    (∀ i j, (T * B) i j = B i j * s (a j)) ↔
    (∀ p, ∀ v ∈ piece a B p, T.mulVec v = s p • v) := by
  constructor
  · rintro h p _ ⟨u, hu, rfl⟩
    rw [Matrix.mulVec_mulVec]
    ext i
    change (∑ j, (T * B) i j * u j) = s p * ∑ j, B i j * u j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j = p
    · rw [h i j, hj, mul_comm (B i j), mul_assoc]
    · rw [hu j hj, mul_zero, mul_zero, mul_zero]
  · intro h i j
    have he := congrFun (h (a j) _ (column_in_piece a B j)) i
    change (T * B) i j = s (a j) * B i j at he
    exact he.trans (mul_comm ..)

theorem torus_eq_of_pieces_eq (w : ℤ) (a b : Fin r → ℤ) (B C : Mat r)
    (heq : ∀ p, piece a B p = piece b C p) :
    hodgeTorus w a B = hodgeTorus w b C := by
  have aux (T : Mat r) (z : ℂ) :
      (∀ i j, (T * B) i j = B i j * z ^ a j * (star z) ^ (w - a j)) ↔
      (∀ i j, (T * C) i j = C i j * z ^ b j * (star z) ^ (w - b j)) := by
    let s : ℤ → ℂ := fun p => z ^ p * (star z) ^ (w - p)
    simp only [mul_assoc]
    change (∀ i j, (T * B) i j = B i j * s (a j)) ↔
      (∀ i j, (T * C) i j = C i j * s (b j))
    rw [column_action_iff, column_action_iff]
    simp only [heq]
  ext T
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, (aux T z).mp h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z, hz, (aux T z).mpr h⟩

/-- The point group only depends on the pure Hodge structure in a
fixed marking, including when the enumerations of types differ. -/
theorem pointGroup_eq_of_pieces_eq (w : ℤ) (a b : Fin r → ℤ) (B C : Mat r)
    (heq : ∀ p, piece a B p = piece b C p) :
    pointGroup w a B = pointGroup w b C := by
  unfold pointGroup
  rw [torus_eq_of_pieces_eq w a b B C heq]

theorem conclusion_of_constant_pieces {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (hc : ∀ x y p, piece V.label (V.H x x) p = piece V.label (V.H y y) p)
    (A : Set X) : LocusConclusion V.data A := by
  apply conclusion_of_constant_point_tests V hs _ A
  intro x y k ht
  rwa [pointGroup_eq_of_pieces_eq _ _ _ _ _ (hc x y)] at ht

end ZilberPink.Coordinates
