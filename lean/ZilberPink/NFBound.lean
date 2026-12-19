import ZilberPink.NFMass

/-!
# The strict bound after summing over conjugate layers
-/

namespace ZilberPink.Coordinates.FixedPart.Layers

open FiniteMonodromy

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {e : ℝ} (J : Layers w a)

theorem strict_bound (he : 0 < e) (ht : J.Tilt e) (hB : Polarized w a Q B) (hv : star v = v) (hn : v ≠ 0) :
    (1 + 2 * e) * (∑ p ∈ J.edges, J.coeff e p^2 * mass w a Q B v (p - 1)) <
      4 * (J.pencil e he).total Q B v := by
  let N := mass w a Q B v
  let f := fun p => (1 + 2 * e) * J.coeff e (p + 1)^2
  have hs : ∀ p, p - 1 ∉ J.indices → J.coeff e p^2 * N (p - 1) = 0 := by
    intro p hp
    apply mul_eq_zero_of_right
    by_contra h
    obtain ⟨i, hi⟩ := label_of_mass h
    exact hp (hi ▸ J.center i)
  rw [J.total_eq he hB hv, J.sum_succ _ hs]
  simp only [add_sub_cancel_right, Finset.mul_sum, ← mul_assoc]
  change (∑ p ∈ J.indices, f p * N p) < ∑ p ∈ J.indices, 4 * N p
  have hlt (p : ℤ) (hp : 0 < N p) : (f p + f (w - p)) * N p < (4 + 4) * N p := by
    apply mul_lt_mul_of_pos_right _ hp
    obtain ⟨i, rfl⟩ := label_of_mass hp.ne'
    unfold f
    rw [← mul_add]
    linarith only [ht i]
  have hle (p : ℤ) : (f p + f (w - p)) * N p ≤ (4 + 4) * N p := by
    rcases (mass_nonneg hB v p).eq_or_lt with h | h
    · simp [N, ← h]
    exact (hlt p h).le
  obtain ⟨p, hp, he'⟩ := J.exists_mass_pos hB hn
  have hh := Finset.sum_lt_sum (fun p (_ : p ∈ J.indices) => hle p) ⟨p, hp, hlt p he'⟩
  have h := J.paired_sum hB hv f
  have k := J.paired_sum hB hv (fun _ => 4)
  dsimp only [N] at hh ⊢
  linarith only [hh, h, k]

theorem sum_errors (e : ℝ) (g : ℤ → Vec r) (hg : ∀ p ∈ J.edges, g p ∈ piece a B (p - 1)) :
    ∑ p ∈ J.edges, J.coeff e p * (energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p)) =
      4 * ∑ p ∈ J.edges, energy w (p - 1) Q (g p) := by
  let t := fun p => energy w (p - 1) Q (g p)
  have h (p : ℤ) : energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p) =
      t (w + 1 - p) + t p := by
    have k := energy_star w (w + 1 - p - 1) Q (g (w + 1 - p))
    rw [show w - (w + 1 - p - 1) = p by omega] at k
    rw [k, energy_neg_pred w p, sub_neg_eq_add]
  have hf := sum_flip J.flip (fun p => J.coeff e (w + 1 - p) * t p)
  simp only [sub_sub_cancel] at hf
  simp only [h, mul_add]
  rw [Finset.sum_add_distrib, hf, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← add_mul, add_comm (J.coeff e (w + 1 - p))]
  by_cases hz : g p = 0
  · simp [t, hz]
  obtain ⟨i, hi⟩ := label_of_nonzero (hg p hp) hz
  have he : a i + 1 = p := by omega
  rw [J.coeff_flip e (he ▸ J.upper i) (hi ▸ J.center i)]

end ZilberPink.Coordinates.FixedPart.Layers
