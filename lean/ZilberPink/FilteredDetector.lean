import ZilberPink.DetectorWeight
import ZilberPink.TensorTransport

/-!
# Testing weight zero in a filtration frame

Changes of filtration frame cannot lower the total circle weight. In
a splitting frame, complex conjugation reverses it. For a real tensor
it therefore suffices to test the negative weights in any frame of
the filtration, including a holomorphic frame along a plot.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B S T : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {s t : Word r m k} {v : Word r m k → ℂ}

private theorem act_ne_zero_of_rho (h : rho m k T s t ≠ 0) (i : Fin k) :
    act m T (s i).1 (t i).1 ≠ 0 := by
  intro hz
  have he : Stack.block (act m T) (s i) (t i) = 0 := by simp [Stack.block, hz]
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) he)

/-- Triangularity of an operator on the original filtration passes
to the tensor action on ordered minors. -/
theorem rho_zero_of_weight_lt (hT : ∀ i j, a i < a j → T i j = 0)
    (hst : weight w a s < weight w a t) : rho m k T s t = 0 := by
  by_contra hn
  apply hst.not_ge
  apply Finset.sum_le_sum
  intro i _
  exact le_of_not_gt (fun h => act_ne_zero_of_rho hn i (act_zero_of_label_lt m hT h))

/-- Vanishing below a fixed threshold in the source frame implies
the same vanishing in the target frame when every step is included. -/
theorem vanishing_below_of_step_le (hB : B.det ≠ 0) (hS : S.det ≠ 0)
    (hle : ∀ p, step a B p ⊆ step a S p) {b : ℤ}
    (h : ∀ t, weight w a t < b → (rho m k B⁻¹).mulVec v t = 0) :
    ∀ s, weight w a s < b → (rho m k S⁻¹).mulVec v s = 0 := by
  have hT (i j : Fin r) (hij : a i < a j) : (S⁻¹ * B) i j = 0 :=
    (mem_step_iff a S (isUnit_iff_ne_zero.mpr hS) _ _).mp
      (hle _ (column_mem_step a B j)) i hij.not_ge
  have he : (rho m k (S⁻¹ * B)).mulVec ((rho m k B⁻¹).mulVec v) =
      (rho m k S⁻¹).mulVec v := by
    rw [Matrix.mulVec_mulVec, ← rho_mul, mul_assoc,
      B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), mul_one]
  intro s hs
  rw [← he]
  apply Finset.sum_eq_zero
  intro t _
  change rho m k (S⁻¹ * B) s t * (rho m k B⁻¹).mulVec v t = 0
  by_cases ht : weight w a t < b
  · rw [h t ht, mul_zero]
  · rw [rho_zero_of_weight_lt hT (hs.trans_le (le_of_not_gt ht)), zero_mul]

private theorem conj_column_index (hB : Polarized w a Q B) {i j : Fin r}
    (h : (B⁻¹ * B.map (starRingEnd ℂ)) i j ≠ 0) : a i = w - a j := by
  obtain ⟨u, hu, he⟩ := hB.realForm _ _ (column_in_piece a B j)
  by_contra hn
  apply h
  change (B⁻¹).mulVec (star (fun l => B l j)) i = 0
  rw [← he, Matrix.mulVec_mulVec, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB.basis),
    Matrix.one_mulVec]
  exact hu i hn

/-- In splitting coordinates conjugation exchanges opposite weights. -/
theorem rho_conj_weight (hB : Polarized w a Q B)
    (h : rho m k (B⁻¹ * B.map (starRingEnd ℂ)) s t ≠ 0) :
    weight w a s = - weight w a t := by
  simp only [weight, label, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j hj
  have hp : pad (B⁻¹ * B.map (starRingEnd ℂ)) ((s i).1 j) ((t i).1 j) ≠ 0 :=
    fun he => act_ne_zero_of_rho h i (Finset.prod_eq_zero hj he)
  generalize (s i).1 j = x at hp ⊢
  generalize (t i).1 j = y at hp ⊢
  rcases x with _ | x <;> rcases y with _ | y
  · simp
  · exact (hp rfl).elim
  · exact (hp rfl).elim
  · have he := conj_column_index hB hp
    change 2 * a x - w = -(2 * a y - w)
    omega

/-- Reality forces the opposite positive weights to vanish as well. -/
theorem weight_zero_of_real (hB : Polarized w a Q B) (hv : star v = v)
    (h : ∀ s, weight w a s < 0 → (rho m k B⁻¹).mulVec v s = 0) :
    ∀ s, weight w a s ≠ 0 → (rho m k B⁻¹).mulVec v s = 0 := by
  let u := (rho m k B⁻¹).mulVec v
  have hu : (rho m k B).mulVec u = v := by
    unfold u
    rw [Matrix.mulVec_mulVec, ← rho_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB.basis),
      rho_one, Matrix.one_mulVec]
  have hc : star ((rho m k B).mulVec u) = ((rho m k B).map (starRingEnd ℂ)).mulVec (star u) :=
    funext fun i => (starRingEnd ℂ).map_mulVec (rho m k B) u i
  have he : (rho m k (B⁻¹ * B.map (starRingEnd ℂ))).mulVec (star u) = u := by
    rw [rho_mul, rho_conj, ← Matrix.mulVec_mulVec, ← hc, hu, hv]
  intro s hs
  rcases lt_or_gt_of_ne hs with hn | hp
  · exact h s hn
  change u s = 0
  rw [← he]
  apply Finset.sum_eq_zero
  intro t _
  change rho m k (B⁻¹ * B.map (starRingEnd ℂ)) s t * star (u t) = 0
  by_cases hz : rho m k (B⁻¹ * B.map (starRingEnd ℂ)) s t = 0
  · rw [hz, zero_mul]
  · have ht := rho_conj_weight hB hz
    rw [show u t = 0 from h t (by omega), star_zero, mul_zero]

/-- A real tensor has weight zero in the Hodge splitting exactly when
its coordinates below weight zero vanish in any filtration frame. -/
theorem weight_zero_iff_filtered (hB : Polarized w a Q B) (hv : star v = v)
    (hS : S.det ≠ 0) (hf : ∀ p, step a S p = step a B p) :
    (∀ s, weight w a s ≠ 0 → (rho m k B⁻¹).mulVec v s = 0) ↔
      ∀ s, weight w a s < 0 → (rho m k S⁻¹).mulVec v s = 0 := by
  constructor
  · intro h
    exact vanishing_below_of_step_le hB.basis hS (fun p => (hf p).ge)
      (fun t ht => h t ht.ne)
  · intro h
    exact weight_zero_of_real hB hv
      (vanishing_below_of_step_le hS hB.basis (fun p => (hf p).le) h)

end ZilberPink.Coordinates.Tensor
