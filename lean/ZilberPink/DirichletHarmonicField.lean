import ZilberPink.DirichletHarmonicTime
import ZilberPink.DirichletHarmonicDivergence

/-!
# Spatial derivatives of the pencil and its scalar flux
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Filter Hermitian Set
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ} {s : ℝ}

def testField (s : ℝ) (H K : ℂ → Mat r) (z : ℂ) := test s (H z) (K z)

def flux (s : ℝ) (H K : ℂ → Mat r) (v : ℂ) (z : ℂ) :=
  (vel H v z * testField s H K z).trace.re

def rate (s : ℝ) (H K : ℂ → Mat r) (v : ℂ) (z : ℂ) :=
  timeRate s (H z) (K z) (vel H v z) (vel K v z)

theorem dual_vel (hh : ContDiffAt ℝ 1 H z) (h : ∀ᶠ y in 𝓝 z, (H y).PosDef) (v : ℂ) :
    Dual (H z) (vel H v z) (vel H v z) :=
  Dual.of_inverse_mul h.self_of_nhds.isHermitian (unitdet h.self_of_nhds)
    (tangent_hermitian (hh.differentiableAt one_ne_zero) (h.mono fun _ hy => hy.isHermitian) v)

theorem smooth_testField (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : s ∈ Icc 0 1) : ContDiffAt ℝ 1 (testField s H K) z := by
  have hj : ContDiffAt ℝ 1 (blendField (fun _ => s) K H) z := smoothBlend hk hh contDiffAt_const
  have hi := smoothInv hj (blend_pos k h hs)
  exact (hi.mul hk).sub (hi.mul hh)

theorem derivative_testField (hh : ContDiffAt ℝ 1 H z) (hk : ContDiffAt ℝ 1 K z)
    (h : (H z).PosDef) (k : (K z).PosDef) (hs : s ∈ Icc 0 1) (v : ℂ) :
    D v (testField s H K) z = fieldRate s (H z) (K z) (vel H v z) (vel K v z) := by
  let J := blendField (fun _ => s) K H
  let F := testField s H K
  have hj : ContDiffAt ℝ 1 J z := smoothBlend hk hh contDiffAt_const
  have hf : ContDiffAt ℝ 1 F z := smooth_testField hh hk h k hs
  have hp : (J z).PosDef := blend_pos k h hs
  have he : J * F =ᶠ[𝓝 z] K - H := by
    filter_upwards [hj.continuousAt (Units.isOpen.mem_nhds hp.isUnit)] with t ht
    change J t * ((J t)⁻¹ * K t - (J t)⁻¹ * H t) = K t - H t
    rw [← mul_sub,← mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ht),one_mul]
  have hd := ((hj.differentiableAt one_ne_zero).hasFDerivAt.mul' (hf.differentiableAt one_ne_zero).hasFDerivAt)
  have hq := (hk.differentiableAt one_ne_zero).hasFDerivAt.sub (hh.differentiableAt one_ne_zero).hasFDerivAt
  have hv := DFunLike.congr_fun ((hd.congr_of_eventuallyEq he.symm).unique hq) v
  change J z * D v F z + D v J z * F z = D v K z - D v H z at hv
  have hJ : D v J z = s • D v K z + (1-s) • D v H z := by
    exact DFunLike.congr_fun ((((hk.differentiableAt one_ne_zero).hasFDerivAt.const_smul s).add
      ((hh.differentiableAt one_ne_zero).hasFDerivAt.const_smul (1-s))).fderiv) v
  have hr (M : ℂ → Mat r) (hM : (M z).PosDef) : D v M z = M z * vel M v z := by
    rw [vel,Pi.mul_apply,Pi.inv_apply,← mul_assoc,mul_nonsing_inv _ (unitdet hM),one_mul]
  have hb := congrArg ((J z)⁻¹ * ·) hv
  dsimp only at hb
  rw [mul_add,← mul_assoc,nonsing_inv_mul _ (unitdet hp),one_mul,← mul_assoc,hJ,mul_add,
    mul_smul_comm,mul_smul_comm,mul_sub,hr K k,hr H h,← mul_assoc,← mul_assoc] at hb
  have ht := eq_sub_of_add_eq hb
  rw [sub_eq_add_neg,add_comm,← neg_mul] at ht
  exact ht.trans (field_identity (interpolate h k hs) _ _)

theorem smooth_flux (h : MetricGerm H z) (hk : ContDiffAt ℝ 1 K z) (k : (K z).PosDef)
    (hs : s ∈ Icc 0 1) (v : ℂ) : ContDiffAt ℝ 1 (flux s H K v) z := by
  have hh := h.smooth.at.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have ht := smooth_testField hh hk h.positive.self_of_nhds k hs
  exact (realTrace r).contDiff.contDiffAt.comp z (((smooth_vel h v).at.of_le (by simp)).mul ht)

theorem derivative_flux (h : MetricGerm H z) (hk : ContDiffAt ℝ 1 K z) (k : (K z).PosDef)
    (hs : s ∈ Icc 0 1) (v : ℂ) :
    D v (flux s H K v) z =
      (vel H v z * fieldRate s (H z) (K z) (vel H v z) (vel K v z)).trace.re +
        (D v (vel H v) z * testField s H K z).trace.re := by
  have hh := h.smooth.at.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have ht := smooth_testField hh hk h.positive.self_of_nhds k hs
  have hd := ((smooth_vel h v).diff.hasFDerivAt.mul' (ht.differentiableAt one_ne_zero).hasFDerivAt)
  have he := DFunLike.congr_fun ((realTrace r).hasFDerivAt.comp z hd).fderiv v
  change D v (flux s H K v) z =
    (vel H v z * D v (testField s H K) z + D v (vel H v) z * testField s H K z).trace.re at he
  rw [he,derivative_testField hh hk h.positive.self_of_nhds k hs,trace_add,Complex.add_re]

theorem differential_bound (h : MetricGerm H z) (hk : ContDiffAt ℝ 1 K z)
    (k : ∀ᶠ y in 𝓝 z, (K y).PosDef) (hs : s ∈ Ioc 0 1) (he : tension H z = 0) :
    2 * (D 1 (flux s H K 1) z + D Complex.I (flux s H K Complex.I) z) ≤
      rate s H K 1 z + rate s H K Complex.I z := by
  have hh := h.smooth.at.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hl (v : ℂ) := lower h.positive.self_of_nhds k.self_of_nhds (dual_vel hh h.positive v) (dual_vel hk k v) hs
  have ht (v : ℂ) := derivative_flux h hk k.self_of_nhds ⟨hs.1.le,hs.2⟩ v
  have hz := congrArg (fun M => (M * testField s H K z).trace.re) ((tension_eq h).symm.trans he)
  simp only [add_mul,trace_add,Complex.add_re,zero_mul,trace_zero,Complex.zero_re] at hz
  rw [ht,ht,rate,rate]
  linarith only [hz,hl 1,hl Complex.I]

end
end ZilberPink.Energy.Dirichlet.Comparison
