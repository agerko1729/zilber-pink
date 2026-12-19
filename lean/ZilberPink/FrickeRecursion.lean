import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Trace recurrences for a pair of invertible two by two matrices
-/

namespace ZilberPink.Fricke

open Matrix

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

variable {K : Type*} [CommRing K]

theorem trace_square (A : Mat K) : (A*A).trace = A.trace^2 - 2*A.det := by
  simp [trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring

private theorem sandwich (U A V : Mat K) :
    (U*A*A*V).trace = A.trace * (U*A*V).trace - A.det * (U*V).trace := by
  simp only [trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring

private theorem switch (U A B : Mat K) :
    (U*B*A).trace = A.trace*(U*B).trace + B.trace*(U*A).trace +
      ((A*B).trace-A.trace*B.trace)*U.trace - (U*A*B).trace := by
  simp only [trace_fin_two,mul_apply,Fin.sum_univ_two]
  ring

private theorem triple (U A B : Mat K) :
    (U*B*A*B).trace = (A*B).trace*(U*B).trace + B.det*((U*A).trace - A.trace*U.trace) := by
  simp only [trace_fin_two,det_fin_two,mul_apply,Fin.sum_univ_two]
  ring

variable {G : Type*} [Group G] (ρ : G →* Mat K)

abbrev tr (g : G) := (ρ g).trace

theorem repeat_at (g a w : G) :
    tr ρ (g*a*a*w) = tr ρ a * tr ρ (g*a*w) - (ρ a).det * tr ρ (g*w) := by
  simpa only [tr,map_mul] using sandwich (ρ g) (ρ a) (ρ w)

theorem repeat_last (g a : G) :
    tr ρ (g*a*a) = tr ρ a * tr ρ (g*a) - (ρ a).det * tr ρ g := by
  simpa using repeat_at ρ g a 1

theorem swap_last (g a b : G) :
    tr ρ (g*b*a) = tr ρ a*tr ρ (g*b) + tr ρ b*tr ρ (g*a) +
      (tr ρ (a*b)-tr ρ a*tr ρ b)*tr ρ g - tr ρ (g*a*b) := by
  simpa only [tr,map_mul] using switch (ρ g) (ρ a) (ρ b)

theorem triple_last (g a b : G) :
    tr ρ (g*b*a*b) = tr ρ (a*b)*tr ρ (g*b) + (ρ b).det*(tr ρ (g*a) - tr ρ a*tr ρ g) := by
  simpa only [tr,map_mul] using triple (ρ g) (ρ a) (ρ b)

theorem inverse_at (g a w : G) :
    (ρ a).det * tr ρ (g*a⁻¹*w) = tr ρ a * tr ρ (g*w) - tr ρ (g*a*w) := by
  have h := repeat_at ρ (g*a⁻¹) a w
  rw [inv_mul_cancel_right] at h
  exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.mp h)

end ZilberPink.Fricke
