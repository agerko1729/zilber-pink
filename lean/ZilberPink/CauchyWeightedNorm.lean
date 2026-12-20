import ZilberPink.CauchyMultiply

/-!
# Polynomially bounded linear functionals on tuples of tests
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

open WeightedPlane
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

abbrev Functional (A : PlaneAtlas Ω) (ι : Type) := Test A ι →ₗ[ℂ] ℂ

def Bounded (T : Functional A ι) := ∃ (n : ℕ) (c : ℝ), 0 ≤ c ∧
  ∀ f, ‖T f‖ ≤ c * ‖lifts (lift n) f‖

def component (i : ι) (b : tests A) : Functional A ι := (pairing b).comp (LinearMap.proj i)

theorem component_le (i : ι) (b : tests A) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ n f, ‖component i b f‖ ≤ c * ‖lifts (lift n) f‖ := by
  let c := ‖lp A ⟨star b.val,test_star b.property⟩‖
  have hc : 0 ≤ c := norm_nonneg _
  refine ⟨c,hc,fun n f => (pairing_le b (f i)).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
  exact (norm_lp_le_lift n _).trans (norm_le_pi_norm (lifts (lift n) f) i)

theorem coordinate_le (x : ℂ) (n : ℕ) (f : Test A ι) :
    ‖lifts (lift n) (coordinate A x f)‖ ≤ (1+‖x‖) * ‖lifts (lift (n+1)) f‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => le_trans ?_
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (lifts (lift (n+1)) f) i) (by positivity))
  refine lp_le fun y => ?_

  let z := A.proj y
  let a := (h z : ℂ)
  let u := a^n * (f i).val y
  change ‖a^n * ((z-x) * (f i).val y)‖ ≤ (1+‖x‖)*‖a^(n+1) * (f i).val y‖
  have ht : ‖z-x‖ ≤ (1+‖x‖)*‖a‖ := by
    rw [show ‖a‖ = h z by simp [a,abs_of_pos (h_pos z)],h]
    nlinarith only [norm_sub_le z x,sq_nonneg (‖z‖-1),mul_nonneg (norm_nonneg x) (sq_nonneg ‖z‖)]
  calc
    _ = ‖z-x‖ * ‖u‖ := by rw [← norm_mul,mul_left_comm]
    _ ≤ ((1+‖x‖)*‖a‖)*‖u‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    _ = _ := by rw [mul_assoc,← norm_mul,pow_succ',mul_assoc]

end CauchySystem
end
end ZilberPink.RiemannCover
