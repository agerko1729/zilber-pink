import ZilberPink.QPArc
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Separation almost everywhere on a real segment of a complex arc

The initial value supplies the lower bound at each scale. The
other values of the arc need only land in the same locus.
-/

namespace ZilberPink.Separation

open Set Filter Metric MeasureTheory MvPolynomial
open scoped Topology
noncomputable section

variable {d : ℕ} {S : Set (Fin d → ℂ)} {u : ℂ → Fin d → ℂ}

theorem separated_holomorphic_ae {I : Type} (F : ℕ → Finset I) (f : I → ℂ → ℂ) (B : ℕ → ℕ) :
    ∀ᵐ t : ℝ, ‖(t:ℂ)‖ ≤ 1/32 → ∀ᶠ k in atTop,
      (F k).card ≤ 2^(B k) → ∀ i ∈ F k, DiskBounds (f i) (B k) →
        (2 : ℝ)⁻¹ ^ diskCost (B k) k ≤ ‖f i t‖ := by
  choose Z hZ he using fun k => cover_holomorphic_scale (F k) f (B k) k
  let N := fun k => B k + (2 * B k + 1)
  let ρ := fun k => (2 : ℝ)⁻¹ ^ (N k + k)
  have hm (k) : (Z k).card * ρ k ≤ (2 : ℝ)⁻¹ ^ k := calc
    _ ≤ (2 : ℝ)^N k * ρ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hZ k) (by unfold ρ; positivity)
    _ = _ := by simp [ρ,pow_add,inv_pow]
  filter_upwards [avoid_disks_ae Z ρ hm 0] with t ht hh
  simp only [zero_add] at ht
  exact ht.mono fun k h hF i hi hb => he k hF i hi hb t hh h

private theorem dyadic_lower {k c b : ℕ} (hk : 2 ≤ k) (hb : b+1 ≤ c) :
    (2:ℝ)⁻¹ ^ (k^c) ≤ Real.exp (-((k:ℝ)^b)) := by
  have h₂ : 1 ≤ 2 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : 2 * (k:ℝ)^b ≤ (k:ℝ)^c := calc
    _ ≤ (k:ℝ)*(k:ℝ)^b := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    _ = (k:ℝ)^(b+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast show 1 ≤ k by omega) hb
  rw [Real.exp_neg,inv_pow]
  apply inv_anti₀ (Real.exp_pos _)
  have he : (2:ℝ)^(k^c) = Real.exp ((k:ℝ)^c * Real.log 2) := by
    rw [← Nat.cast_pow,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [he,Real.exp_le_exp]
  calc
    _ ≤ (k:ℝ)^b * (2 * Real.log 2) := le_mul_of_one_le_right (by positivity) h₂
    _ = (2 * (k:ℝ)^b) * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

theorem SeparatedOn.arc_ae (hs : SeparatedOn S (u 0)) (hu : AnalyticOnNhd ℂ u (closedBall 0 1)) :
    ∀ᵐ t : ℝ, ‖(t:ℂ)‖ ≤ 1/32 → u t ∈ S → SeparatedOn S (u t) := by
  classical
  obtain ⟨_,b,hb⟩ := hs
  let c := 10*(2+d)+b+1
  let F := fun k => ((Precision.tests_finite _ _).subset (affineTests_subset d k)).toFinset
  let f := fun (p : MvPolynomial (Fin d) ℂ) z => eval (u z) p
  have hf (p) : DifferentiableOn ℂ (f p) (closedBall 0 1) := fun z hz =>
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hu z hz)) p).differentiableAt.differentiableWithinAt
  filter_upwards [separated_holomorphic_ae F f (fun k => k^c)] with t ht hsmall hS
  refine ⟨hS,1+c*2,?_⟩
  filter_upwards [ht hsmall,hb,affineTests_upper hu,eventually_ge_atTop 17] with k hg hh hupper hk p hp hn
  have hpow {i : ℕ} (hi : i ≤ c) : k ^ i ≤ k ^ c := Nat.pow_le_pow_right (by omega) hi
  have hN : (F k).card ≤ 2 ^ (k^c) := by
    rw [show (F k).card = (affineTests d k).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact (affineTests_card (by omega)).trans (Nat.pow_le_pow_right (by decide) (hpow (by unfold c; omega)))
  have hd : DiskBounds (f p) (k^c) := ⟨hf p,
    fun x hx => (hupper p hp x hx).trans (pow_le_pow_right₀ (by norm_num) (hpow (by unfold c; omega))),
    0,by simp,(dyadic_lower (by omega) (by unfold c; omega)).trans (hh p hp hn)⟩
  apply le_trans _ (hg hN p (by simpa [F] using hp) hd)
  have hA : (diskCost (k^c) k : ℝ) ≤ (k : ℝ)^(1+c*2) := by
    exact_mod_cast disk_cost_bound hk (by unfold c; omega : 1 ≤ c)
  rw [Real.exp_neg,inv_pow]
  exact inv_anti₀ (by positivity) ((Precision.two_pow_le_exp _).trans (Real.exp_le_exp.mpr hA))

end
end ZilberPink.Separation
