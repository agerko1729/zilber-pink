import ZilberPink.QPDisks
import ZilberPink.QPDivided

/-!
# Simultaneous lower bounds on a holomorphic arc

The estimates for each function can use a different point
of the inner disk. The point in the conclusion is common
to all functions at all sufficiently large scales.
-/

namespace ZilberPink.Separation

open Filter Metric

def DiskBounds (f : ℂ → ℂ) (B : ℕ) : Prop :=
  DifferentiableOn ℂ f (closedBall 0 1) ∧
    (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ (2 : ℝ)^B) ∧
    ∃ z, ‖z‖ ≤ 1 / 32 ∧ (2 : ℝ)⁻¹ ^ B ≤ ‖f z‖

def diskCost (B k : ℕ) := (B + (2*B+1) + k) * (2*B+1) + B + 1

private theorem disks_at_scale {I : Type} (F : Finset I) (f : I → ℂ → ℂ) (B k : ℕ) :
    ∃ Z : Finset ℂ, Z.card ≤ 2 ^ (B + (2*B+1)) ∧
      (F.card ≤ 2^B → ∀ i ∈ F, DiskBounds (f i) B → ∀ y, ‖y‖ ≤ 1 / 32 →
        (∀ z ∈ Z, (2 : ℝ)⁻¹ ^ (B + (2*B+1) + k) ≤ dist y z) →
        (2 : ℝ)⁻¹ ^ diskCost B k ≤ ‖f i y‖) := by
  classical
  by_cases hF : F.card ≤ 2^B
  swap
  · exact ⟨∅, by simp, fun hh => (hF hh).elim⟩
  let n := 2*B+1
  let δ := (2 : ℝ)⁻¹ ^ (B + n + k)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbound : (2 : ℝ)^B < 2^n * (2 : ℝ)⁻¹ ^ B := by
    rw [show n = (B+1)+B by unfold n; omega, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, pow_succ]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) B]
  have hd (i : I) : ∃ Z : Finset ℂ, Z.card ≤ n ∧ (DiskBounds (f i) B → ∀ y, ‖y‖ ≤ 1 / 32 →
      (∀ z ∈ Z, δ ≤ dist y z) → (2 : ℝ)⁻¹ ^ diskCost B k ≤ ‖f i y‖) := by
    by_cases h : DiskBounds (f i) B
    swap
    · exact ⟨∅, by simp, fun hh => (h hh).elim⟩
    obtain ⟨hf,hu,x,hx,hl⟩ := h
    obtain ⟨Z,hZ,he⟩ := sublevel_disks n (by positivity) hδ hδ' hf hu hx hl hbound
    refine ⟨Z,hZ,fun _ y hy ht => ?_⟩
    rw [diskCost, pow_succ, pow_add, pow_mul]
    exact he y hy ht
  choose Z hZ he using hd
  refine ⟨F.biUnion Z, ?_, fun _ i hi hb y hy ht => he i hb y hy fun z hz => ht z (Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)⟩
  calc
    _ ≤ ∑ i ∈ F, (Z i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F, n := Finset.sum_le_sum fun i _ => hZ i
    _ = F.card * n := by simp
    _ ≤ 2^B * 2^n := Nat.mul_le_mul hF Nat.lt_two_pow_self.le
    _ = _ := (pow_add ..).symm

theorem exists_separated_holomorphic {I : Type} (F : ℕ → Finset I) (f : I → ℂ → ℂ) (B : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ z : ℂ, ‖z‖ < ε ∧ ∀ᶠ k in atTop,
      (F k).card ≤ 2^(B k) → ∀ i ∈ F k, DiskBounds (f i) (B k) →
        (2 : ℝ)⁻¹ ^ diskCost (B k) k ≤ ‖f i z‖ := by
  choose Z hZ he using fun k => disks_at_scale (F k) f (B k) k
  let N := fun k => B k + (2 * B k + 1)
  let ρ := fun k => (2 : ℝ)⁻¹ ^ (N k + k)
  have hm (k) : (Z k).card * ρ k ≤ (2 : ℝ)⁻¹ ^ k := calc
    _ ≤ (2 : ℝ)^N k * ρ k := mul_le_mul_of_nonneg_right (by exact_mod_cast hZ k) (by unfold ρ; positivity)
    _ = _ := by simp [ρ, pow_add, inv_pow]
  obtain ⟨z,hz,h⟩ := exists_avoiding_disks Z ρ hm 0 (lt_min hε (by norm_num : (0 : ℝ) < 1 / 32))
  rw [dist_zero_right, lt_min_iff] at hz
  exact ⟨z,hz.1,h.mono fun k hh hF i hi hb => he k hF i hi hb z hz.2.le hh⟩

alias cover_holomorphic_scale := disks_at_scale

end ZilberPink.Separation
