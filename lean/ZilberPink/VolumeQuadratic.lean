import ZilberPink.VolumeIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact change of the quadratic distance under a shift
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (x y : X)

theorem U_shift (a b s : ℝ) : V.U (V.sh a x) (V.sh b y) s = V.U x y (s+a-b) := by
  let f (t : ℝ) := V.U (V.sh a x) (V.sh b y) t - V.U x y (t+a-b)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h := (V.U_deriv (V.sh a x) (V.sh b y) t).sub
      ((V.U_deriv x y (t+a-b)).comp t (((hasDerivAt_id t).add_const a).sub_const b))
    rw [V.F_shift,mul_one,sub_self] at h
    exact h
  obtain ⟨c,hc⟩ := V.cover y x
  obtain ⟨t,h₁,h₂⟩ := ((V.U_large (V.sh a x) (V.sh b y)).and (eventually_ge_atTop (c-a+b))).exists
  have hh := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) s t
  unfold f at hh
  rw [h₁,V.U_zero x y (s := t+a-b) (hc.trans (V.order x (by linarith))),sub_self] at hh
  exact sub_eq_zero.mp hh

theorem U_reverse (s : ℝ) :
    V.U x y s + V.U y x (-s) = V.E x y + 2*s*(V.v x-V.v y) + s^2 := by
  let f (t : ℝ) := V.U x y t + V.U y x (-t) - t*(2*(V.v x-V.v y)) - t*t
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h := (((V.U_deriv x y t).add ((V.U_deriv y x (-t)).comp t (hasDerivAt_id t).neg)).sub
      ((hasDerivAt_id t).mul_const (2*(V.v x-V.v y)))).sub ((hasDerivAt_id t).mul (hasDerivAt_id t))
    exact h.congr_deriv (by dsimp; linarith only [V.F_reverse x y t])
  have hh := is_const_of_deriv_eq_zero (fun u => (hf u).differentiableAt) (fun u => (hf u).deriv) s 0
  unfold f at hh
  simp only [neg_zero,zero_mul,sub_zero] at hh
  unfold E
  linarith only [hh]

theorem E_shift (s : ℝ) : V.E (V.sh s x) y = V.E x y + 2*s*(V.v x-V.v y) + s^2 := by
  rw [← V.U_reverse]
  conv_lhs => rw [← V.zero y,E,V.U_shift,V.U_shift]
  simp

end Volume

end
end ZilberPink.Transport
