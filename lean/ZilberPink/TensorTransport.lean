import ZilberPink.SplitAnalytic
import ZilberPink.TensorLabel

/-!
# Filtration transport in tensor coordinates

In splitting frames, a map transporting the Hodge filtration cannot
lower the Hodge index. Its complex conjugate cannot raise it, by
opposition of the filtrations. The two inequalities persist in tensor
powers with a trivial summand.
-/

namespace ZilberPink.Coordinates.Tensor

open Matrix ZilberPink.SplitAnalytic

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B D T : Mat r}
  {Q R : Matrix (Fin r) (Fin r) ℚ}

theorem transport_zero (hD : Polarized w a R D)
    (hm : ∀ p, T.mulVec '' step a B p = step a D p) {i j : Fin r} (hij : a i < a j) :
    (D⁻¹ * T * B) i j = 0 := by
  have hv : T.mulVec (B.col j) ∈ step a D (a j) := by
    rw [← hm]
    exact ⟨_, column_mem_step a B j, rfl⟩
  have hz := (mem_step_iff a D (isUnit_iff_ne_zero.mpr hD.basis) _ _).1 hv i hij.not_ge
  rw [mulVec_mulVec] at hz
  exact hz

/-- An element of the opposite step has no component in the given
Hodge index. -/
private theorem opposite_zero (hD : Polarized w a R D) {i : Fin r} {v : Vec r}
    (hv : v ∈ step a D (w + 1 - a i)) : (D⁻¹).mulVec (star v) i = 0 := by
  have he := congrArg (D⁻¹).mulVec (projector_kills a D hD (a i) hv)
  rw [mulVec_zero, mulVec_mulVec, projector, op, ← mul_assoc, ← mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD.basis), one_mul, ← mulVec_mulVec] at he
  simpa only [mulVec_diagonal, above, if_pos (le_refl (a i)), one_mul, Pi.zero_apply] using
    congrFun he i

theorem conj_transport_zero (hB : Polarized w a Q B) (hD : Polarized w a R D)
    (hm : ∀ p, T.mulVec '' step a B p = step a D p) {i j : Fin r} (hji : a j < a i) :
    (D⁻¹ * T.map (starRingEnd ℂ) * B) i j = 0 := by
  have hv : T.mulVec (star (B.col j)) ∈ step a D (w + 1 - a i) := by
    rw [← hm]
    exact ⟨_, piece_le_step (by omega : w + 1 - a i ≤ w - a j)
      (hB.realForm _ _ (column_in_piece a B j)), rfl⟩
  have hc (v : Vec r) : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) := by
    funext k
    exact (starRingEnd ℂ).map_mulVec T v k
  have hz := opposite_zero hD hv
  rw [hc, star_star, mulVec_mulVec] at hz
  exact hz

private theorem pad_le (hT : ∀ i j, a i < a j → T i j = 0)
    {i j : Option (Fin r)} (h : pad T i j ≠ 0) :
    j.elim 0 (fun v => 2 * a v - w) ≤ i.elim 0 (fun u => 2 * a u - w) := by
  rcases i with _ | u <;> rcases j with _ | v
  · exact le_rfl
  · exact (h rfl).elim
  · exact (h rfl).elim
  · have hv : a v ≤ a u := le_of_not_gt fun hh => h (hT u v hh)
    change 2 * a v - w ≤ 2 * a u - w
    omega

/-- A nonzero tensor entry has nonzero factors. Each preserves the
trivial summand or takes a Hodge index to a weakly larger index. -/
theorem act_zero_of_label_lt (m : ℕ) (hT : ∀ i j, a i < a j → T i j = 0)
    {i j : Slot r m} (hij : label w a i < label w a j) : act m T i j = 0 := by
  by_contra hn
  apply hij.not_ge
  apply Finset.sum_le_sum
  intro k hk
  exact pad_le hT (fun h => hn (Finset.prod_eq_zero hk h))

theorem act_zero_of_label_gt (m : ℕ) (hT : ∀ i j, a j < a i → T i j = 0)
    {i j : Slot r m} (hji : label w a j < label w a i) : act m T i j = 0 := by
  have he : act m T i j = act m T.transpose j i := by
    apply Finset.prod_congr rfl
    intro k _
    cases i k <;> cases j k <;> rfl
  rw [he]
  exact act_zero_of_label_lt m (fun u v => hT v u) hji

theorem act_transport_zero (m : ℕ) (hD : Polarized w a R D)
    (hm : ∀ p, T.mulVec '' step a B p = step a D p)
    {i j : Slot r m} (hij : label w a i < label w a j) :
    act m (D⁻¹ * T * B) i j = 0 :=
  act_zero_of_label_lt (a := a) (T := D⁻¹ * T * B) m
    (fun u v h => transport_zero (i := u) (j := v) hD hm h) hij

theorem act_conj_transport_zero (m : ℕ) (hB : Polarized w a Q B) (hD : Polarized w a R D)
    (hm : ∀ p, T.mulVec '' step a B p = step a D p)
    {i j : Slot r m} (hji : label w a j < label w a i) :
    act m (D⁻¹ * T.map (starRingEnd ℂ) * B) i j = 0 :=
  act_zero_of_label_gt (a := a) (T := D⁻¹ * T.map (starRingEnd ℂ) * B) m
    (fun u v h => conj_transport_zero (i := u) (j := v) hB hD hm h) hji

end ZilberPink.Coordinates.Tensor
