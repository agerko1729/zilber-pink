import ZilberPink.DirichletDistanceSquare
import ZilberPink.DirichletHarmonicField

/-!
# Spatial derivatives of the relative metric
-/

namespace ZilberPink.Energy.Dirichlet.TraceDistance

open Matrix Hermitian Comparison Filter
open scoped ComplexOrder Matrix.Norms.Frobenius Topology ContDiff
noncomputable section

variable {r : ℕ} {H K : ℂ → Mat r} {z : ℂ}

def ratio (H K : ℂ → Mat r) := H⁻¹ * K

def gapVel (H K : ℂ → Mat r) (v : ℂ) := vel K v - vel H v

def part (H K : ℂ → Mat r) := realTrace r ∘ ratio H K

def Q (H K : ℂ → Mat r) := part H K + part K H

theorem smooth_ratio (h : MetricGerm H z) (k : MetricGerm K z) : Smooth (ratio H K) z := h.inverse.mul k.smooth

theorem smooth_part (h : MetricGerm H z) (k : MetricGerm K z) : Smooth (part H K) z :=
  (smooth_ratio h k).mono fun _ ht => (realTrace r).contDiff.contDiffAt.comp _ ht

theorem smooth_Q (h : MetricGerm H z) (k : MetricGerm K z) : Smooth (Q H K) z :=
  (smooth_part h k).add (smooth_part k h)

private theorem d_mul (h : Smooth H z) (k : Smooth K z) (v : ℂ) :
    D v (H*K) z = H z * D v K z + D v H z * K z :=
  DFunLike.congr_fun (h.diff.hasFDerivAt.mul' k.diff.hasFDerivAt).fderiv v

private theorem d_trace (h : Smooth H z) (v : ℂ) :
    D v (realTrace r ∘ H) z = (D v H z).trace.re :=
  DFunLike.congr_fun ((realTrace r).hasFDerivAt.comp z h.diff.hasFDerivAt).fderiv v

theorem d_ratio (h : MetricGerm H z) (k : MetricGerm K z) (v : ℂ) :
    D v (ratio H K) z = ratio H K z * vel K v z - vel H v z * ratio H K z := by
  have he : D v H⁻¹ z = -((H z)⁻¹ * D v H z * (H z)⁻¹) :=
    derivativeInv (h.smooth.at.of_le (by simp)) h.positive.self_of_nhds v
  rw [ratio,d_mul h.inverse k.smooth,he]
  simp only [vel,Pi.mul_apply,Pi.inv_apply,mul_assoc,← mul_assoc (K z) (K z)⁻¹,
    mul_nonsing_inv _ k.unit,one_mul,neg_mul,sub_eq_add_neg]

theorem d_ratio_adj (h : MetricGerm H z) (k : MetricGerm K z) (v : ℂ) :
    D v (ratio H K) z = (H z)⁻¹ * (gapVel H K v z)ᴴ * K z := by
  have ha := dual_vel (h.smooth.at.of_le (by simp)) h.positive v
  have hb := dual_vel (k.smooth.at.of_le (by simp)) k.positive v
  have he : (H z)⁻¹ * (vel H v z)ᴴ = vel H v z * (H z)⁻¹ := by
    nth_rw 2 [ha.eq h.unit]
    rw [mul_assoc,mul_nonsing_inv _ h.unit,mul_one]
  rw [d_ratio h k,ratio,Pi.mul_apply,Pi.inv_apply,gapVel,Pi.sub_apply,conjTranspose_sub,mul_sub,sub_mul,he]
  simp only [mul_assoc,show K z * vel K v z = (vel K v z)ᴴ * K z from hb]

theorem d_part (h : MetricGerm H z) (k : MetricGerm K z) (v : ℂ) :
    D v (part H K) z = (ratio H K z * gapVel H K v z).trace.re := by
  rw [part,d_trace (smooth_ratio h k),d_ratio h k,gapVel,Pi.sub_apply,mul_sub,trace_sub,trace_sub,
    trace_mul_comm (vel H v z)]

theorem d_Q (h : MetricGerm H z) (k : MetricGerm K z) (v : ℂ) :
    D v (Q H K) z = diff (H z) (K z) (gapVel H K v z) := by
  have hg := (smooth_part h k).diff.hasFDerivAt.add (smooth_part k h).diff.hasFDerivAt
  have ht : D v (Q H K) z = D v (part H K) z + D v (part K H) z := DFunLike.congr_fun hg.fderiv v
  rw [ht,d_part h k,d_part k h,diff,pair_one,pair_one]
  simp only [ratio,gapVel,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,mul_sub,trace_sub,Complex.sub_re]
  ring

theorem dd_part (h : MetricGerm H z) (k : MetricGerm K z) (v : ℂ) :
    D v (D v (part H K)) z = pair (H z) (K z) (gapVel H K v z) (gapVel H K v z) +
      (ratio H K z * (D v (vel K v) z - D v (vel H v) z)).trace.re := by
  have he : D v (part H K) =ᶠ[𝓝 z] realTrace r ∘ (ratio H K * gapVel H K v) :=
    (h.near.and k.near).mono fun _ hh => d_part hh.1 hh.2 v
  have hd : D v (D v (part H K)) z = D v (realTrace r ∘ (ratio H K * gapVel H K v)) z :=
    DFunLike.congr_fun he.fderiv_eq v
  have ha := smooth_ratio h k
  have hb : Smooth (gapVel H K v) z := (smooth_vel k v).sub (smooth_vel h v)
  have hg : D v (gapVel H K v) z = D v (vel K v) z - D v (vel H v) z :=
    DFunLike.congr_fun ((smooth_vel k v).diff.hasFDerivAt.sub (smooth_vel h v).diff.hasFDerivAt).fderiv v
  rw [hd,d_trace (ha.mul hb),d_mul ha hb,d_ratio_adj h k,hg,trace_add,Complex.add_re,add_comm]
  rfl

theorem lap_part (h : MetricGerm H z) (k : MetricGerm K z) :
    Weak.lap (part H K) z =
      pair (H z) (K z) (gapVel H K 1 z) (gapVel H K 1 z) +
      pair (H z) (K z) (gapVel H K Complex.I z) (gapVel H K Complex.I z) +
      (ratio H K z * (tension K z - tension H z)).trace.re := by
  change D 1 (D 1 (part H K)) z + D Complex.I (D Complex.I (part H K)) z = _
  rw [dd_part h k,dd_part h k,tension_eq k,tension_eq h]
  simp only [mul_add,mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

end
end ZilberPink.Energy.Dirichlet.TraceDistance
