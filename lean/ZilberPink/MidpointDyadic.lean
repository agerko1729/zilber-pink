import ZilberPink.MidpointChoice
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Scaled distances between radial dyadic points
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

namespace HasMidpoints

section
variable (h : HasMidpoints X) (a : X)

def point : ℕ → X → X
  | 0,x => x
  | n+1,x => h.half a (point n x)

def radial (x y : X) (n : ℕ) := (2:ℝ)^n * dist (h.point a n x) (h.point a n y)

theorem radial_anti (x y : X) : Antitone (h.radial a x y) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [radial,radial,point,point,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.half_contract _ _ _) (by positivity)

theorem radial_le (x y : X) (n : ℕ) : h.radial a x y n ≤ dist x y := by
  simpa only [radial,pow_zero,one_mul,point] using h.radial_anti a x y (Nat.zero_le n)

theorem radial_point (x : X) (n : ℕ) : (2:ℝ)^n * dist a (h.point a n x) = dist a x := by
  induction n with
  | zero => simp [point]
  | succ n ih => rw [point,pow_succ,mul_assoc,(h.half_dists _ _).1,ih]

end

variable {Y : Type*} [MetricSpace Y] (h : HasMidpoints Y) (a : Y) {f : Y → Y}
    (hf : Isometry f) (he : f a = a)
include hf he

theorem half_map (x : Y) : f (h.half a x) = h.half a (f x) := by
  have hm := h.mid a (f x) (f (h.half a x))
  have ha (z : Y) : dist a (f z) = dist a z := by rw [← he,hf.dist_eq,he]
  rw [ha,ha,hf.dist_eq,dist_comm (h.half a (f x))] at hm
  have h₁ := congrArg (fun x : ℝ => x^2) (h.half_dists a x).1
  have h₂ := congrArg (fun x : ℝ => x^2) (h.half_dists a x).2
  apply eq_of_dist_eq_zero
  nlinarith only [hm,h₁,h₂]

theorem point_map (x : Y) (n : ℕ) : f (h.point a n x) = h.point a n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [point,point,h.half_map a hf he,ih]

end HasMidpoints

end
end ZilberPink.Trace.Rectangle
