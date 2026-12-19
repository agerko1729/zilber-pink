import ZilberPink.LegendreDomains
import ZilberPink.LegendreInteger
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Integral changes of branch on the two half-planes
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Patch

variable {z : ℂ}

def shift (z : ℂ) : ℤ := if 0 < z.im then unit else -unit

theorem shift_cast (h : z.im ≠ 0) : (shift z:ℂ) = delta z := by
  rcases h.lt_or_gt with h | h
  · rw [shift,if_neg (not_lt_of_ge h.le),Int.cast_neg,unit_cast,delta_lower h]
  · rw [shift,if_pos h,unit_cast,delta_upper h]

theorem shift_S (h : z.im ≠ 0) : shift (S z) = -shift z := by
  rcases h.lt_or_gt with h | h
  · simp [shift,S_im,h,not_lt_of_ge h.le]
  · simp [shift,S_im,h,not_lt_of_ge h.le]

theorem tau_T (h : z.im ≠ 0) : tau (T z) = tau z + shift z := by
  rw [shift_cast h,delta]
  ring

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev ZMat := Matrix (Fin 2) (Fin 2) ℤ

def sheet (q : ℤ) : Patch → G
  | middle => 1
  | left => ⟨!![1,q;0,1],by simp [Matrix.det_fin_two]⟩
  | right => ⟨!![-q,-1;1,0],by simp [Matrix.det_fin_two]⟩

def transition (i j : Patch) (z : ℂ) : G := sheet (shift z) i * (sheet (shift z) j)⁻¹

theorem transition_self (i : Patch) (z : ℂ) : transition i i z = 1 := mul_inv_cancel _

theorem transition_comp (i j k : Patch) (z : ℂ) :
    transition i j z * transition j k z = transition i k z := by
  simp [transition,mul_assoc]

theorem near_shift (h : z.im ≠ 0) : ∀ᶠ y in 𝓝 z, shift y = shift z := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with y hy
    rw [shift,shift,if_neg (not_lt_of_ge h.le),if_neg (not_lt_of_ge hy.le)]
  filter_upwards [open_upper.mem_nhds h] with y hy
  change 0 < y.im at hy
  rw [shift,shift,if_pos h,if_pos hy]

theorem near_transition {i j : Patch} (hi : z ∈ i.region) (hj : z ∈ j.region) :
    ∀ᶠ y in 𝓝 z, transition i j y = transition i j z := by
  by_cases h : i = j
  · subst j
    simp only [transition_self,eventually_true]
  exact (near_shift (overlap hi hj h)).mono fun y he => by rw [transition,transition,he]

end Patch
end
end ZilberPink.Legendre
