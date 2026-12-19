import ZilberPink.RectangleDiagonal

/-!
# The long external reading estimates a squared distance
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X] {b e p u m q : X} {a : ℝ}

theorem upper {u p w : X} {a H D : ℝ} (hs : 1 < H) (hpu : dist p u ^ 2 = a^2)
    (hp : dist p w ^ 2 = (H-1)^2*a^2 + D) :
    dist u w ^ 2 ≤ H^2*a^2 + D + D/(H-1) := by
  have ht := dist_triangle u p w
  rw [dist_comm u p] at ht
  have h := pow_le_pow_left₀ dist_nonneg ht 2
  have hs' : 0 < H-1 := sub_pos.mpr hs
  have he := mul_le_mul_of_nonneg_right h hs'.le
  have hb := sq_nonneg ((H-1)*dist p u - dist p w)
  have hh : (dist u w ^ 2 - (H^2*a^2 + D)) * (H-1) ≤ D := by
    calc
      _ ≤ (dist p u + dist p w)^2*(H-1) - (H^2*a^2 + D)*(H-1) := by linarith only [he]
      _ ≤ H*(H-1)*dist p u ^ 2 + H*dist p w ^ 2 - (H^2*a^2 + D)*(H-1) := by nlinarith only [hb]
      _ = _ := by rw [hp,hpu]; ring
  linarith only [(le_div_iff₀ hs').mpr hh]

/-- ADC (H5) under the midpoint and distance hypotheses, also for a collapsed square. -/
theorem Square.read (h : HasMidpoints X) (s : Square b e p u m q a) (w : X) (H D : ℝ) (hH : 1 < H)
    (hp : dist p w ^ 2 = (H-1)^2*a^2 + D) (hq : dist q w ^ 2 = (H-2)^2*a^2 + D) :
    0 ≤ dist u w ^ 2 - H^2*a^2 - D ∧ dist u w ^ 2 - H^2*a^2 - D ≤ D/(H-1) :=
  ⟨by linarith only [s.lower h w H D hp hq],by linarith only [upper hH s.pu hp]⟩

end
end ZilberPink.Trace.Rectangle
