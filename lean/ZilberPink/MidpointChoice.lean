import ZilberPink.MidpointPenalty

/-!
# The radial midpoint map from a fixed origin
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

namespace HasMidpoints

variable (h : HasMidpoints X) (a : X)

def half (x : X) := (h a x).choose

theorem mid (x : X) : Midpoint a x (h.half a x) := (h a x).choose_spec

theorem half_dists (x : X) :
    2*dist a (h.half a x) = dist a x ∧ 2*dist x (h.half a x) = dist a x := by
  have ha := h.mid a x a
  have hb := h.mid a x x
  rw [dist_comm (h.half _ _),dist_self,dist_comm x a] at ha
  rw [dist_comm (h.half _ _),dist_self] at hb
  have ht := dist_triangle a (h.half a x) x
  rw [dist_comm (h.half a x) x] at ht
  have h₁ : 2*dist a (h.half a x) ≤ dist a x := by nlinarith only [ha,dist_nonneg (x := a) (y := x)]
  have h₂ : 2*dist x (h.half a x) ≤ dist a x := by nlinarith only [hb,dist_nonneg (x := a) (y := x)]
  constructor <;> linarith only [ht,h₁,h₂]

theorem half_contract (x y : X) : 2*dist (h.half a x) (h.half a y) ≤ dist x y := by
  have hu := h.mid a x (h.half a y)
  have hv := h.mid a y x
  rw [dist_comm (h.half a y) x,dist_comm y x] at hv
  rw [← (h.half_dists a y).1] at hv
  nlinarith only [hu,hv,dist_nonneg (x := x) (y := y)]

theorem continuous_half : Continuous (h.half a) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε,hε,fun y hy => ?_⟩
  linarith only [h.half_contract a y x,hy,hε]

end HasMidpoints

end
end ZilberPink.Trace.Rectangle
