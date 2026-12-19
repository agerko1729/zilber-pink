import ZilberPink.VolumeLattice

/-!
# Shifted joins and the directed triangle inequality for their thresholds
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

def F (x y : X) (s : ℝ) := V.gain (V.sh s x) y

theorem F_shift (x y : X) (a b s : ℝ) : V.F (V.sh a x) (V.sh b y) s = V.F x y (s+a-b) := by
  unfold F
  rw [V.add,← V.gain_shift _ _ (-b),V.add,V.add,neg_add_cancel,V.zero]
  rw [show -b+(s+a) = s+a-b by ring]

theorem F_nonneg (x y : X) (s : ℝ) : 0 ≤ V.F x y s :=
  sub_nonneg.mpr (V.mono le_sup_left)

theorem F_zero {x y : X} {s : ℝ} (h : y ≤ V.sh s x) : V.F x y s = 0 := by
  unfold F gain
  rw [sup_eq_left.mpr h,sub_self]

theorem F_reverse (x y : X) (s : ℝ) : V.F x y s - V.F y x (-s) = V.v y - V.v x - s := by
  have he : V.gain (V.sh (-s) y) x = V.gain y (V.sh s x) := by
    rw [← V.gain_shift _ _ s,V.add,add_neg_cancel,V.zero]
  unfold F
  rw [he,gain,gain,sup_comm y,V.unit]
  ring

theorem F_anti (x y : X) : Antitone (V.F x y) := by
  intro s t h
  have he := V.increment (V.order x h) y
  unfold F gain
  linarith only [he]

theorem F_diff (x y : X) {s t : ℝ} (h : s ≤ t) : V.F x y s - V.F x y t ≤ t-s := by
  linarith only [V.F_reverse x y s,V.F_reverse x y t,V.F_anti y x (neg_le_neg h)]

theorem F_continuous (x y : X) : Continuous (V.F x y) := by
  apply Metric.continuous_iff.mpr
  intro s ε hε
  refine ⟨ε,hε,fun t ht => ?_⟩
  rw [Real.dist_eq,abs_lt] at ht ⊢
  rcases le_total t s with h|h
  · constructor <;> linarith only [ht.1,hε,V.F_diff x y h,V.F_anti x y h]
  · constructor <;> linarith only [ht.2,hε,V.F_diff x y h,V.F_anti x y h]

theorem F_triangle (x y z : X) (s t : ℝ) : V.F x z (s+t) ≤ V.F x y s + V.F y z t := by
  unfold F
  rw [add_comm s t,← V.add,← V.gain_shift (V.sh s x) y t]
  exact V.gain_triangle _ _ _

end Volume

end
end ZilberPink.Transport
