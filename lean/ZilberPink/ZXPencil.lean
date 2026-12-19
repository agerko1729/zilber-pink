import ZilberPink.ZXWeight
import ZilberPink.NFMass
import ZilberPink.NCCauchy

/-!
# Uniform polarization estimate at fixed rank

Compress the indices in the coefficients, keeping the
original layers, cuts, energies and conjugation. On a
real vector the total remains the squared Hodge norm.
The exponent is independent of weight and Hodge labels.
-/

namespace ZilberPink.Coordinates.FixedPart

open SplitAnalytic FiniteMonodromy

namespace Layers

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {e : ℝ} (J : Layers w a)

theorem balanced_total_eq (he : 0 < e) (hB : Polarized w a Q B) (hv : star v = v) :
    (J.balancedPencil e he).total Q B v = ∑ p ∈ J.indices, mass w a Q B v p := by
  change (∑ p ∈ J.edges, J.balancedCoeff e p * energy w p Q ((projector a B p).mulVec v)) = _
  rw [J.balanced_sum_coeff]
  simp only [← energy_component hB]
  change (∑ p ∈ J.indices, J.balancedWeight e p * mass w a Q B v p) = _
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [J.paired_sum hB hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ hp => by rw [J.balanced_weight_flip e hp]

theorem balanced_strict_bound (he : 0 < e) (ht : J.Balanced e) (hB : Polarized w a Q B) (hv : star v = v) (hn : v ≠ 0) :
    (1 + 2 * e) * (∑ p ∈ J.edges, J.balancedCoeff e p^2 * mass w a Q B v (p - 1)) <
      4 * (J.balancedPencil e he).total Q B v := by
  let N := mass w a Q B v
  let f := fun p => (1 + 2 * e) * J.balancedCoeff e (p + 1)^2
  have hs : ∀ p, p - 1 ∉ J.indices → J.balancedCoeff e p^2 * N (p - 1) = 0 := by
    intro p hp
    apply mul_eq_zero_of_right
    by_contra h
    obtain ⟨i, hi⟩ := label_of_mass h
    exact hp (hi ▸ J.center i)
  rw [J.balanced_total_eq he hB hv, J.sum_succ _ hs]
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

theorem balanced_sum_errors (e : ℝ) (g : ℤ → Vec r) (hg : ∀ p ∈ J.edges, g p ∈ piece a B (p - 1)) :
    ∑ p ∈ J.edges, J.balancedCoeff e p * (energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p)) =
      4 * ∑ p ∈ J.edges, energy w (p - 1) Q (g p) := by
  let t := fun p => energy w (p - 1) Q (g p)
  have h (p : ℤ) : energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p) =
      t (w + 1 - p) + t p := by
    have k := energy_star w (w + 1 - p - 1) Q (g (w + 1 - p))
    rw [show w - (w + 1 - p - 1) = p by omega] at k
    rw [k, energy_neg_pred w p, sub_neg_eq_add]
  have hf := sum_flip J.flip (fun p => J.balancedCoeff e (w + 1 - p) * t p)
  simp only [sub_sub_cancel] at hf
  simp only [h, mul_add]
  rw [Finset.sum_add_distrib, hf, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← add_mul, add_comm (J.balancedCoeff e (w + 1 - p))]
  by_cases hz : g p = 0
  · simp [t, hz]
  obtain ⟨i, hi⟩ := label_of_nonzero (hg p hp) hz
  have he : a i + 1 = p := by omega
  rw [J.balanced_coeff_flip e (he ▸ J.upper i) (hi ▸ J.center i)]

theorem good_balanced (he : 0 < e) (ht : J.Balanced e) : (J.balancedPencil e he).Good := by
  intro Q B hB v hv hn
  constructor
  · rw [J.balanced_total_eq he hB hv]
    exact Finset.sum_pos' (fun p _ => mass_nonneg hB v p) (J.exists_mass_pos hB hn)
  rintro g hg ⟨p, hp, hg'⟩
  let X := ∑ q ∈ J.edges, J.balancedCoeff e q^2 * mass w a Q B v (q - 1)
  let Y := ∑ q ∈ J.edges, energy w (q - 1) Q (g q)
  have hy : 0 < Y := Finset.sum_pos' (fun q hq => energy_nonneg hB (hg q hq))
    ⟨p, hp, hB.positive _ _ (hg p hp) hg'⟩
  have hx : (1 + 2 * e) * X < 4 * (J.balancedPencil e he).total Q B v := J.balanced_strict_bound he ht hB hv hn
  change (1 + 2 * e) * ‖∑ q ∈ J.edges, (J.balancedCoeff e q : ℂ) * cross w q Q v (g q)‖ ^ 2 <
    4 * (J.balancedPencil e he).total Q B v * ∑ q ∈ J.edges, J.balancedCoeff e q *
      (energy w q Q (star (g (w + 1 - q))) - energy w q Q (g q))
  rw [J.balanced_sum_errors e g hg]
  calc
    _ ≤ (1 + 2 * e) * (4 * X * Y) :=
      mul_le_mul_of_nonneg_left (weighted_cross_bound hB J.edges (J.balancedCoeff e) v g hg) (by linarith)
    _ = ((1 + 2 * e) * X) * (4 * Y) := by ring
    _ < 4 * (J.balancedPencil e he).total Q B v * (4 * Y) := mul_lt_mul_of_pos_right hx (by linarith)

end Layers

theorem uniform_goodPencil (r : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℤ, ∀ a : Fin r → ℤ, ∃ D : Pencil w a, D.Good ∧ D.e = e := by
  obtain ⟨e,he,ht⟩ := Layers.uniform_balanced r
  refine ⟨e,he,fun w a => ?_⟩
  obtain ⟨J,hJ⟩ := exists_small_layers w a
  exact ⟨J.balancedPencil e he,J.good_balanced he (ht w a J hJ),rfl⟩

end ZilberPink.Coordinates.FixedPart
