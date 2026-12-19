import ZilberPink.VolumeTestStep
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Both oriented tail integrals and the mean of the volume law
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory
variable (a b : X)

theorem test (s : ℝ) : (V.law a b).test false s = V.F a b s := by
  obtain ⟨x,hx⟩ := V.cover b a
  have he (n : ℕ) : |V.error a b s| ≤ step n := by
    obtain ⟨m,hm⟩ := exists_nat_gt ((x-s)/step n)
    rw [div_lt_iff₀ (step_pos n)] at hm
    have ht := hx.trans (V.order a (show x ≤ s+m*step n by linarith))
    have h := V.error_grid a b s n m
    rw [V.error_zero a b ht,V.tail_high a b ht,sub_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_left (step_pos n).le (V.tail_range a b s).2)
  have hs : Tendsto step atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto hs (.of_forall he)))

theorem mean : (V.law a b).mean = V.v b-V.v a := by
  obtain ⟨t,ht⟩ := V.cover a b
  let s := -t-1
  have he : a ≤ V.sh (-(s+1)) b := by simpa [s] using ht
  have hz : (V.law a b).test true (-s) = 0 := by
    apply integral_eq_zero_of_ae
    exact (V.ae_gt a b he).mono fun y hy =>
      max_eq_right (show -y - -s ≤ 0 by linarith only [hy])
  have hr := (V.law a b).test_reverse s
  rw [hz,V.test,V.F_low (s := s) (he.trans (V.order b (by linarith)))] at hr
  linarith only [hr]

theorem reverse (s : ℝ) : (V.law a b).test true s = V.F b a s := by
  have he := (V.law a b).test_reverse (-s)
  rw [neg_neg,V.test,V.mean] at he
  have hh := V.F_reverse a b (-s)
  rw [neg_neg] at hh
  linarith only [he,hh]

theorem firstAbove (s : ℝ) : (V.law a b).firstAbove s = V.F a b s + V.F b a s := by
  rw [Law.firstAbove,V.test,V.reverse]

end Volume

end
end ZilberPink.Transport
