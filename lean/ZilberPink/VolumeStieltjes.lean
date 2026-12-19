import ZilberPink.VolumeUpperTail
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Stieltjes probability measure of a pair of shifted lattices
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory
variable (a b : X)

theorem tail_high {s : ℝ} (hs : b ≤ V.sh s a) : V.tail a b s = 0 := by
  refine le_antisymm (ciSup_le fun n => ?_) (V.tail_range a b s).1
  unfold slopeTail
  rw [V.F_zero hs]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [V.F_nonneg a b (s+step n)]) (step_pos n).le

theorem tail_low {s : ℝ} (hs : a ≤ V.sh (-(s+1)) b) : V.tail a b s = 1 := by
  have h := V.le_tail a b s 0
  rw [slopeTail,show step 0=1 from pow_zero _,div_one,V.F_low hs,
    V.F_low (s := s) (hs.trans (V.order b (by linarith)))] at h
  linarith only [h,(V.tail_range a b s).2]

def cdf : StieltjesFunction ℝ where
  toFun s := 1-V.tail a b s
  mono' := fun _ _ h => sub_le_sub_left (V.tail_anti a b h) _
  right_continuous' s := continuousWithinAt_const.sub (V.tail_continuousRight a b s)

theorem cdf_top : Tendsto (V.cdf a b) atTop (𝓝 1) := by
  obtain ⟨s,hs⟩ := V.cover b a
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  change 1 = 1-V.tail a b t
  rw [V.tail_high a b (hs.trans (V.order a ht)),sub_zero]

theorem cdf_bot : Tendsto (V.cdf a b) atBot (𝓝 0) := by
  obtain ⟨s,hs⟩ := V.cover a b
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (-s-1)] with t ht
  change 0 = 1-V.tail a b t
  rw [V.tail_low a b (s := t) (hs.trans (V.order b (by linarith))),sub_self]

def measure := (V.cdf a b).measure

instance : IsProbabilityMeasure (V.measure a b) :=
  (V.cdf a b).isProbabilityMeasure (V.cdf_bot a b) (V.cdf_top a b)

theorem measure_upper (s : ℝ) : V.measure a b (Ioi s) = ENNReal.ofReal (V.tail a b s) := by
  rw [measure,StieltjesFunction.measure_Ioi _ (V.cdf_top a b)]
  change ENNReal.ofReal (1-(1-V.tail a b s)) = _
  simp

end Volume

end
end ZilberPink.Transport
