import ZilberPink.VolumeThreshold
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating threshold gains on the bounded lattice
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open MeasureTheory intervalIntegral
variable (x y : X)

/-- Twice the integrated gain, with the upper limit in the zero range. -/
def U (s : ℝ) := 2 * ∫ u in s..(V.cover y x).choose, V.F x y u

theorem U_zero {s : ℝ} (h : y ≤ V.sh s x) : V.U x y s = 0 := by
  unfold U
  let c := (V.cover y x).choose
  have hc : y ≤ V.sh c x := (V.cover y x).choose_spec
  have he : EqOn (V.F x y) (fun _ => 0) (uIcc s c) := by
    intro t ht
    rcases min_le_iff.mp ht.1 with h₁|h₂
    · exact V.F_zero (h.trans (V.order x h₁))
    · exact V.F_zero (hc.trans (V.order x h₂))
  rw [integral_congr he]
  simp

theorem U_large : ∀ᶠ s : ℝ in atTop, V.U x y s = 0 := by
  obtain ⟨t,ht⟩ := V.cover y x
  exact (eventually_ge_atTop t).mono fun _ h => V.U_zero x y (ht.trans (V.order x h))

theorem U_deriv (s : ℝ) : HasDerivAt (V.U x y) (-(2*V.F x y s)) s := by
  have h := V.F_continuous x y
  have he := integral_hasDerivAt_left (h.intervalIntegrable s (V.cover y x).choose)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  unfold U
  simpa only [mul_neg] using he.const_mul 2

theorem U_anti : Antitone (V.U x y) := by
  apply antitone_of_hasDerivAt_nonpos (V.U_deriv x y)
  exact fun t => neg_nonpos.mpr (mul_nonneg (by norm_num) (V.F_nonneg x y t))

theorem U_nonneg (s : ℝ) : 0 ≤ V.U x y s := by
  obtain ⟨t,ht,hs⟩ := ((V.U_large x y).and (eventually_ge_atTop s)).exists
  rw [← ht]
  exact V.U_anti x y hs

def E := V.U x y 0 + V.U y x 0

theorem E_nonneg : 0 ≤ V.E x y := add_nonneg (V.U_nonneg x y 0) (V.U_nonneg y x 0)

theorem E_symm : V.E x y = V.E y x := add_comm _ _

theorem E_self : V.E x x = 0 := by
  unfold E
  rw [V.U_zero x x (V.zero x).ge,zero_add]

end Volume

end
end ZilberPink.Transport
