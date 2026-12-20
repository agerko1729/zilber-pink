import ZilberPink.CauchyWeightedNorm
import ZilberPink.CauchyVectorDivide

/-!
# A uniform bound for the Cauchy kernels near a point off the support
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

variable {f : Test A ι} {x : ℂ}

theorem Clear.estimate (hx : Clear f x) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 x, ‖lifts (lift n) (CauchySystem.divided f t)‖ ≤ C := by
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.mp hx.near
  let c := (δ/2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c*‖lifts (lift n) f‖,?_⟩
  filter_upwards [Metric.ball_mem_nhds x (half_pos hd)] with t ht
  change dist t x < δ/2 at ht
  have he := hh (ht.trans (half_lt_self hd))
  have hb (i : ι) (z : Ω) (h : (f i).val z ≠ 0) : δ/2 ≤ ‖A.proj z-t‖ := by
    have h' : δ ≤ dist (A.proj z) x := le_of_not_gt fun hv => h ((hh hv i).zero rfl)
    have hk := dist_triangle (A.proj z) t x
    rw [← dist_eq_norm]
    linarith only [hk,h',ht]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => le_trans ?_
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (lifts (lift n) f) i) hc.le)
  apply lp_le
  intro z
  let a := (h (A.proj z) : ℂ)^n
  change ‖a * (CauchySystem.divided f t i).val z‖ ≤ c * ‖a * (f i).val z‖
  rw [he.div_apply]
  by_cases hz : (f i).val z = 0
  · simp [hz]
  rw [← mul_div_assoc,norm_div,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hd) (hb i z hz)) (norm_nonneg _)

end CauchySystem
end
end ZilberPink.RiemannCover
