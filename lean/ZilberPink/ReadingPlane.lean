import ZilberPink.TangentLimit
import ZilberPink.ReadingBlock

/-!
# The two-axis apartment hypothesis for readings on a finite alphabet
-/

/-!
## Squared tangent distances on a two-dimensional apartment
-/

namespace ZilberPink.Trace.Rectangle

open Function Set Filter
open scoped Topology
noncomputable section

open Transport
namespace HasMidpoints

variable {X : Type} [MetricSpace X] (H : HasMidpoints X) (a : X)

/-- Squared lengths on the two independent axes. Degenerate axes
    are allowed. -/
structure Plane (a : X) (A B : ℝ) where
  p : ℝ → ℝ → X
  origin : p 0 0 = a
  square : ∀ x y u v, dist (p x y) (p u v) ^ 2 = A * (x-u)^2 + B * (y-v)^2

variable {a} {A B : ℝ} (L : Plane a A B)

theorem Plane.half (x y : ℝ) : H.half a (L.p x y) = L.p (x/2) (y/2) := by
  have hm := H.mid a (L.p x y) (L.p (x/2) (y/2))
  have hs (u v : ℝ) : dist a (L.p u v)^2 = A * (0-u)^2 + B * (0-v)^2 := by
    simpa only [L.origin] using L.square 0 0 u v
  rw [hs,hs,L.square] at hm
  apply eq_of_dist_eq_zero
  nlinarith only [hm]

theorem Plane.point (x y : ℝ) (n : ℕ) :
    H.point a n (L.p x y) = L.p (x/2^n) (y/2^n) := by
  induction n with
  | zero => simp [HasMidpoints.point]
  | succ n ih => rw [HasMidpoints.point,ih,L.half,pow_succ,div_div,div_div]

theorem Plane.radial (x y u v : ℝ) (n : ℕ) :
    H.radial a (L.p x y) (L.p u v) n ^ 2 = A * (x-u)^2 + B * (y-v)^2 := by
  rw [HasMidpoints.radial,L.point,L.point,mul_pow,L.square]
  field_simp

theorem Plane.log_square (x y u v : ℝ) :
    dist (H.logPoint a (L.p x y)) (H.logPoint a (L.p u v))^2 = A * (x-u)^2 + B * (y-v)^2 :=
  tendsto_nhds_unique ((H.log_converges a _ _).pow 2) (by
    simp only [L.radial H]
    exact tendsto_const_nhds)

end HasMidpoints
end
end ZilberPink.Trace.Rectangle

/-! ## Joint readings on an apartment -/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Trace.Rectangle HasMidpoints

/-- This is a sufficient geometric input from ADC §§B6 and D2.
    An exact factorization of the uniform label into unread data and
    two read factors has an apartment with the indicated squares. -/
structure ReadingPlanes (Ω X : Type) [Fintype Ω] [MetricSpace X] where
  H : HasMidpoints X
  a : X
  read : ∀ {B : Type} [Fintype B], (Ω → B) → X
  relabel : ∀ {B C : Type} [Fintype B] [Fintype C] (r : Ω → B) (p : B ≃ C),
    read (p ∘ r) = read r
  axes : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (L : A × (B × C) ≃ Ω),
    ∃ P : Plane a (Real.log (Fintype.card B)) (Real.log (Fintype.card C)),
      read (fun x => (L.symm x).2.1) = P.p 1 0 ∧ read (fun x => (L.symm x).2.2) = P.p 0 1 ∧
        read (fun x => (L.symm x).2) = P.p 1 1

variable {Ω X B C : Type} [Fintype Ω] [MetricSpace X] [Fintype B] [Fintype C]
  (R : ReadingPlanes Ω X)

def ReadingPlanes.ray (u : Ω → B) := R.H.logPoint R.a (R.read u)

variable [Nonempty B] [Nonempty C]

theorem ReadingPlanes.joint {u : Ω → B} {v : Ω → C} (h : Balanced (fun x => (u x,v x))) :
    dist (R.ray u) (R.ray v)^2 = Real.log (Fintype.card B) + Real.log (Fintype.card C) ∧
    dist (R.ray (fun x => (u x,v x))) (R.ray u)^2 = Real.log (Fintype.card C) := by
  obtain ⟨A,hA,L,hL⟩ := h.frame
  letI := hA
  obtain ⟨P,h₁,h₂,h₃⟩ := R.axes L
  simp only [hL] at h₁ h₂ h₃
  unfold ReadingPlanes.ray
  rw [h₁,h₂,h₃,P.log_square,P.log_square]
  norm_num

end
end ZilberPink.Entropy
