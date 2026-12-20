import ZilberPink.LogDegreeGauge
import ZilberPink.PlaneVariationGrowth
import ZilberPink.LieDescentLocal

/-! Logarithmic realizations on punctured affine lines automatically have rational-function coefficients. -/

namespace ZilberPink.Fuchsian

open Coordinates Filter Matrix Metric
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {p : ℂ} {P : Finset ℂ} {A B : ℂ → Mat r}

private theorem small_norm (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, ‖z-p‖ ≤ 1 := by
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p zero_lt_one)] with z hz
  rw [← dist_eq_norm]
  exact (mem_ball.mp hz).le

theorem PowerBoundAt.sub (ha : PowerBoundAt A p) (hb : PowerBoundAt B p) :
    PowerBoundAt (fun t => A t - B t) p := by
  obtain ⟨n,a,ha⟩ := ha
  obtain ⟨m,b,hb⟩ := hb
  refine ⟨max n m,a+b,?_⟩
  filter_upwards [ha,hb,small_norm p] with t ha hb ht
  have h (k) (hk : k ≤ max n m) := pow_le_pow_of_le_one (norm_nonneg (t-p)) ht hk
  calc
    _ ≤ ‖t-p‖^(max n m) * (‖A t‖ + ‖B t‖) := mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add ((mul_le_mul_of_nonneg_right (h n (le_max_left ..)) (norm_nonneg _)).trans ha)
        ((mul_le_mul_of_nonneg_right (h m (le_max_right ..)) (norm_nonneg _)).trans hb)

theorem LogFrameAt.powerBound (h : LogFrameAt A p) : PowerBoundAt A p := by
  obtain ⟨C,T,K,hc,hi,he⟩ := h
  have ht : PowerBoundAt T p := ⟨1,K,he.mono fun z hz => by simpa only [pow_one] using hz.2.2⟩
  apply ((powerBoundAt_of_meromorphic hi).mul
    ((ht.mul (powerBoundAt_of_meromorphic hc)).sub (powerBoundAt_of_meromorphic hc.deriv))).congr
  filter_upwards [he] with t ht
  change (C t)⁻¹ * (T t * C t - deriv C t) = A t
  have hd : deriv C t = T t * C t - C t * A t := ht.2.1.deriv
  rw [hd,sub_sub_cancel,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht.1)]

theorem LogarithmicEnds.regular (h : LogarithmicEnds P A) (ha : ∀ z ∉ P, AnalyticAt ℂ A z) :
    Regular P A := by
  refine regular_of_power_bounds ha (fun p hp => (h.finite p hp).powerBound) (powerBoundInfinity_of_inv ?_)
  obtain ⟨n,C,hc⟩ := h.infinite.powerBound
  refine ⟨n,C,?_⟩
  filter_upwards [hc,small_norm 0,self_mem_nhdsWithin] with t hc ht hn
  have he : A t⁻¹ = -(t^2) • atInfinity A t := by
    rw [atInfinity,smul_smul,neg_mul_neg,mul_inv_cancel₀ (pow_ne_zero _ (show t ≠ 0 from hn)),one_smul]
  rw [sub_zero] at ht
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hc
  rw [he,norm_smul,norm_neg,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

variable {V : Variation (AffineLine.model P) r}

theorem Realization.analytic_connection (C : Realization V A) {z : ℂ} (hz : z ∉ P) :
    AnalyticAt ℂ A z := by
  let x := AffineLine.of z hz
  have he : ∀ᶠ t in 𝓝 z, (C.C x t).det ≠ 0 ∧ HasDerivAt (C.C x) (A t * C.C x t) t := C.equation_near x
  have ha : AnalyticAt ℂ (C.C x) z := by
    obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp he
    have hd : DifferentiableOn ℂ (C.C x) (ball z s) := fun _ ht => (h ht).2.differentiableAt.differentiableWithinAt
    exact hd.analyticAt (ball_mem_nhds z hs)
  apply (ha.deriv.fun_mul (LogDegree.analytic_inverse ha (C.det x))).congr
  filter_upwards [he] with t ht
  rw [ht.2.deriv,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),mul_one]

theorem Realization.regular_of_logarithmicEnds (C : Realization V A) (h : LogarithmicEnds P A) : Regular P A :=
  h.regular (fun _ hz => C.analytic_connection hz)

end
end ZilberPink.Fuchsian
