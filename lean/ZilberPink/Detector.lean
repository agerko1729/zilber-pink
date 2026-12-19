import ZilberPink.TensorDetector
import ZilberPink.TensorConjugates
import ZilberPink.DetectorAction

/-!
# An integral tensor line detecting a rational algebraic group

Use a large enough padded tensor power and take the span of the
matrices of the group. It is invariant under every automorphism
of the complex field, hence has an integral complex basis. The
maximal minors of its column matrix form an integral tensor. Its
line stabilizer recovers the original group on invertible matrices.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ} {G : Set (Mat r)}

theorem hull_columns_of_map (m : ℕ)
    (hG : ∀ (σ : ℂ ≃+* ℂ) (X : Square r m), X ∈ hull m G → X.map σ ∈ hull m G) :
    ∃ k, ∃ A : Matrix (Slot r m × Slot r m) (Fin k) ℂ,
      FixedSpan.Integral A ∧ LinearIndependent ℂ A.col ∧
        ∀ X, Stack.flatten X ∈ Submodule.span ℂ (Set.range A.col) ↔ X ∈ hull m G := by
  obtain ⟨k, b, hli, hb, hi⟩ :=
    FixedSpan.integral_basis (hull m G) hG
  let A : Matrix (Slot r m × Slot r m) (Fin k) ℂ := fun ij l => b l ij.1 ij.2
  let e := Stack.flatten (I := Slot r m)
  have he : A.col = e.toLinearMap ∘ b := rfl
  refine ⟨k, A, fun ij l => hi l ij.1 ij.2, ?_, ?_⟩
  · rw [he]
    exact hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  · intro X
    rw [he, Set.range_comp, ← Submodule.map_span, hb]
    constructor
    · rintro ⟨Y, hY, heq⟩
      exact e.injective heq ▸ hY
    · exact fun h => ⟨X, h, rfl⟩

theorem hull_columns (m : ℕ) (hG : RationalGroup G) :
    ∃ k, ∃ A : Matrix (Slot r m × Slot r m) (Fin k) ℂ,
      FixedSpan.Integral A ∧ LinearIndependent ℂ A.col ∧
        ∀ X, Stack.flatten X ∈ Submodule.span ℂ (Set.range A.col) ↔ X ∈ hull m G :=
  hull_columns_of_map m (fun σ _ h => map_mem_hull m hG σ h)

theorem line_iff_preserves_hull {A : Matrix (Slot r m × Slot r m) (Fin k) ℂ}
    (ha : LinearIndependent ℂ A.col)
    (hm : ∀ X, Stack.flatten X ∈ Submodule.span ℂ (Set.range A.col) ↔ X ∈ hull m G)
    (T : Mat r) (ht : T.det ≠ 0) :
    (∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec (Plucker.minors A) = c • Plucker.minors A) ↔
      ∀ X ∈ hull m G, act m T * X ∈ hull m G := by
  let L := Stack.block (act m T)
  have hL : Function.Injective L.mulVec := by
    have he : Stack.block (act m T⁻¹) * L = 1 := by
      rw [show L = Stack.block (act m T) from rfl, ← Stack.block_mul, ← act_mul,
        T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht), act_one, Stack.block_one]
    intro v u h
    simpa only [Matrix.mulVec_mulVec, he, Matrix.one_mulVec] using
      congrArg (Stack.block (act m T⁻¹)).mulVec h
  obtain ⟨hli, heq⟩ := Stack.transport_columns L A hL ha
  change (∃ c : ℂ, c ≠ 0 ∧
    (Plucker.power k L).mulVec (Plucker.minors A) = c • Plucker.minors A) ↔ _
  rw [← Plucker.minors_mul_left, ← Plucker.span_eq_iff ha hli, heq]
  constructor
  · intro h X hX
    apply (hm _).mp
    rw [← Stack.block_mulVec]
    exact h _ ((hm _).mpr hX)
  · intro h y hy
    obtain ⟨X, rfl⟩ := Stack.flatten.surjective y
    rw [show L = Stack.block (act m T) from rfl, Stack.block_mulVec, hm]
    exact h X ((hm _).mp hy)

/-- The entries are integers in the standard complex coordinates. -/
def IntegralVec {I : Type} (v : I → ℂ) : Prop :=
  ∀ i, ∃ z : ℤ, (z : ℂ) = v i

/-- A nonzero integral vector whose line has stabilizer exactly `G` in GL. -/
structure LineDetector (G : Set (Mat r)) where
  m : ℕ
  k : ℕ
  v : Word r m k → ℂ
  integral : IntegralVec v
  ne : v ≠ 0
  detects : ∀ T : Mat r, T ∈ G ↔
    T.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec v = c • v

/-- Given a detecting tensor power, the number of columns is
bounded by the dimension of the ambient matrix space. -/
theorem exists_lineDetector_of_degree (hG : RationalGroup G) (m : ℕ)
    (hd : ∀ T : Mat r, T ∈ G ↔
      T.det ≠ 0 ∧ ∀ X ∈ hull m G, act m T * X ∈ hull m G) :
    ∃ D : LineDetector G, D.m = m ∧ D.k ≤ Fintype.card (Slot r m × Slot r m) := by
  obtain ⟨k, A, hi, ha, hm⟩ := hull_columns m hG
  have hk : k ≤ Fintype.card (Slot r m × Slot r m) := by
    simpa only [Fintype.card_fin, Module.finrank_pi] using ha.fintype_card_le_finrank
  refine ⟨⟨m, k, Plucker.minors A, Plucker.minors_lift (Int.castRingHom ℂ) hi,
    Plucker.minors_ne_zero ha, ?_⟩, rfl, hk⟩
  intro T
  rw [hd T]
  by_cases ht : T.det ≠ 0
  · rw [line_iff_preserves_hull ha hm T ht]
  · simp only [ht, false_and]

/-- An explicit instance of Chevalley's line stabilizer theorem over ℚ. -/
theorem exists_lineDetector (hG : RationalGroup G) : Nonempty (LineDetector G) := by
  obtain ⟨m, hd⟩ := exists_detector hG
  obtain ⟨D, _, _⟩ := exists_lineDetector_of_degree hG m (fun T => (hd m le_rfl T).2)
  exact ⟨D⟩

end ZilberPink.Coordinates.Tensor
