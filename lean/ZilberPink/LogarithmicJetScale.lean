import ZilberPink.IntegralLowHeight
import ZilberPink.AAWScale
import Mathlib.Data.Nat.Sqrt

/-!
# An intermediate scale for a chart cost and a lattice height

The logarithm of the lattice height is subpower at
this scale. The chart cost cannot be subpower if the
height itself is at most polynomial in the scale.
-/

namespace ZilberPink.Precision

open Filter

def bandScale (b H : ℕ) : ℕ := max b (2 ^ Nat.sqrt (Nat.log 2 H))

def bandBits (u : ℕ) : ℕ := (Nat.log 2 u + 1)^2 + (Nat.log 2 u + 1)

theorem subpower_bandBits {l : Filter ℕ} {u : ℕ → ℕ} (hu : Tendsto u l atTop) :
    Subpower l (bandBits ∘ u) u := by
  have he (a : ℕ) : ⌊Real.logb 2 (a:ℝ)⌋₊ = Nat.log 2 a := Real.natFloor_logb_natCast 2 a
  have h := subpower_floor_logb_two hu
  simp only [he] at h
  have h' := h.add hu (subpower_const hu 1)
  exact (h'.pow 2).add hu h'

theorem mul_le_bandBits {b H u C : ℕ} (hu : bandScale b H ≤ u) (hC : C ≤ u) : C*H ≤ 2^bandBits u := by
  have hm : Nat.sqrt (Nat.log 2 H) ≤ Nat.log 2 u :=
    Nat.le_log_of_pow_le one_lt_two ((le_max_right _ _).trans hu)
  have hh : Nat.log 2 H + 1 ≤ (Nat.log 2 u + 1)^2 :=
    (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  rw [bandBits,pow_add,mul_comm C H]
  exact Nat.mul_le_mul ((Nat.lt_pow_succ_log_self one_lt_two H).le.trans (Nat.pow_le_pow_right (by decide) hh))
    (hC.trans (Nat.lt_pow_succ_log_self one_lt_two u).le)

theorem bandScale_le_of_polynomial {b H N : ℕ} (hb : 2 ≤ b) (hl : b^2 ≤ bandScale b H) (hh : H ≤ (bandScale b H)^N) :
    bandScale b H ≤ 2^N := by
  let m := Nat.sqrt (Nat.log 2 H)
  have ht : b < bandScale b H := lt_of_lt_of_le (by nlinarith) hl
  have he : bandScale b H = 2^m := max_eq_right (by
    by_contra! h
    exact ht.ne' (max_eq_left h.le))
  rw [he,← pow_mul] at hh
  have hlog : Nat.log 2 H ≤ m*N := by
    exact (Nat.log_mono_right hh).trans_eq (Nat.log_pow one_lt_two _)
  have hm : m*m ≤ m*N := (Nat.sqrt_le _).trans hlog
  have h : m ≤ N := by
    by_cases hz : m = 0
    · exact hz.le.trans (Nat.zero_le _)
    exact (Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hz)).mp hm
  rw [he]
  exact Nat.pow_le_pow_right (by decide) h

end ZilberPink.Precision

namespace ZilberPink.Coordinates.Variation

open Filter
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

noncomputable def bandScale (Z : Subvariety X) := Precision.bandScale (M.chartCost Z) (V.intrinsicHeight Z)

theorem chartCost_le_bandScale (Z : Subvariety X) : M.chartCost Z ≤ V.bandScale Z := le_max_left _ _

theorem tendsto_bandScale {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X}
    (hi : (I : Filter ℕ) ≤ atTop) (hc : ∀ a, a+2 ≤ M.chartCost (Z a)) :
    Tendsto (V.bandScale ∘ Z) (I : Filter ℕ) atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [(eventually_ge_atTop N).filter_mono hi] with a ha
  exact ((ha.trans (Nat.le_add_right ..)).trans (hc a)).trans (V.chartCost_le_bandScale _)

theorem bandScale_contradiction {I : Ultrafilter ℕ} {Z : ℕ → Subvariety X}
    (hi : (I : Filter ℕ) ≤ atTop) (hc : ∀ a, a+2 ≤ M.chartCost (Z a))
    (hl : Subpower I (M.chartCost ∘ Z) (V.bandScale ∘ Z)) {N : ℕ}
    (hh : ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (Z a) ≤ (V.bandScale (Z a))^N) : False := by
  have ht := (V.tendsto_bandScale hi hc).eventually (eventually_gt_atTop (2^N))
  obtain ⟨a,ht,hl,hh⟩ := (ht.and ((hl 2).and hh)).exists
  exact ht.not_ge (Precision.bandScale_le_of_polynomial ((Nat.le_add_left ..).trans (hc a)) hl hh)

end ZilberPink.Coordinates.Variation
