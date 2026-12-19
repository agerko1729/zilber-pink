import ZilberPink.Trace
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Continuity and congruence of dyadic divided differences
-/

namespace ZilberPink.Trace
open Filter Topology Matrix
noncomputable section

theorem continuous_red (n : ℕ) : Continuous (red n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ∀ᶠ y in 𝓝 x, red n y = red n x := by
    filter_upwards [Metric.ball_mem_nhds x (zpow_pos (show (0:ℝ)<2 by norm_num) (-(n : ℤ)))]
      with y hy
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, red, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact le_of_lt hy
  exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)

theorem continuous_divided {F : Type*} [TopologicalSpace F] (n : ℕ) {f : F → ℤ_[2]}
    (h : Continuous (fun x => 2^n * f x)) : Continuous f := by
  have hi : Function.Injective (fun x : ℤ_[2] => 2^n * x) :=
    fun _ _ he => mul_left_cancel₀ (pow_ne_zero n two_ne_zero) he
  exact ((continuous_const.mul continuous_id).isClosedEmbedding hi).isEmbedding.continuous_iff.mpr h

theorem scaled_red {x y : ℤ_[2]} (n k : ℕ) (h : red k x = red k y) :
    red (n+k) (2^n * x) = red (n+k) (2^n * y) := by
  rw [← sub_eq_zero, ← map_sub, red_zero_iff] at h
  rw [← sub_eq_zero, ← map_sub, red_zero_iff, ← mul_sub, pow_add]
  exact mul_dvd_mul_left _ h

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem scaled_matrix_red {X Y : Matrix D D ℤ_[2]} (n k : ℕ)
    (h : (red k).mapMatrix X = (red k).mapMatrix Y) :
    (red (n+k)).mapMatrix ((2 : ℤ_[2])^n • X) =
      (red (n+k)).mapMatrix ((2 : ℤ_[2])^n • Y) := by
  ext i j
  exact scaled_red n k (congrArg (fun A => A i j) h)

theorem exists_divided_matrix {X Y : Matrix D D ℤ_[2]} {n : ℕ}
    (h : (red n).mapMatrix X = (red n).mapMatrix Y) :
    ∃ A : Matrix D D ℤ_[2], (2 : ℤ_[2])^n • A = Y-X := by
  have hd (i j : D) : (2 : ℤ_[2])^n ∣ Y i j - X i j := by
    rw [← red_zero_iff, map_sub, sub_eq_zero]
    exact congrArg (fun A => A i j) h.symm
  choose a ha using hd
  exact ⟨a,Matrix.ext fun i j => (ha i j).symm⟩

theorem unit_of_red_identity {A : Matrix D D ℤ_[2]} (h : (red 2).mapMatrix A = 1) :
    IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).mpr
  have hd : red 2 A.det = red 2 1 := by
    rw [RingHom.map_det, h, Matrix.det_one, map_one]
  have hu : red 1 A.det ≠ 0 := by
    rw [lower_precision (by decide : 1 ≤ 2) hd, map_one]
    decide
  by_contra hn
  apply hu
  rw [red_zero_iff, pow_one]
  exact (PadicInt.norm_lt_one_iff_dvd A.det).mp (PadicInt.not_isUnit_iff.mp hn)

end
end ZilberPink.Trace
