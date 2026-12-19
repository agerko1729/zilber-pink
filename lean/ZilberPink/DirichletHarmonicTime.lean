import ZilberPink.DirichletHarmonicPencil
import ZilberPink.DirichletExhaustDerivative

/-!
# Exact integration of the comparison weight
-/

namespace ZilberPink.Energy.Dirichlet.Comparison

open Matrix Filter Hermitian Set MeasureTheory
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {H K : Mat r} {s : ℝ}

def realTrace (r : ℕ) : Mat r →L[ℝ] ℝ :=
  Complex.reCLM.comp (traceLinearMap (Fin r) ℝ ℂ).toContinuousLinearMap

private theorem derivative_time_aux (h : H.PosDef) (k : K.PosDef) (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun t => t • right t H K) (left s H K * right s H K) s := by
  let J := fun t => blend t K H
  let f := fun t => t • right t H K
  have hd : HasDerivAt J (K-H) s := by
    have ht := ((hasDerivAt_id s).smul_const K).add (((hasDerivAt_id s).const_sub 1).smul_const H)
    simpa only [one_smul,neg_smul,sub_eq_add_neg] using ht
  have hp : (J s).PosDef := blend_pos k h hs
  have hj : DifferentiableAt ℝ J⁻¹ s := by
    rw [show J⁻¹ = Ring.inverse ∘ J from funext fun _ => nonsing_inv_eq_ringInverse _]
    exact ((contDiffAt_ringInverse ℝ hp.isUnit.unit).differentiableAt one_ne_zero).comp s hd.differentiableAt
  have hf : DifferentiableAt ℝ f s := differentiableAt_id.smul (hj.mul (differentiableAt_const K))
  have hh : J * f =ᶠ[𝓝 s] fun t => t • K := by
    filter_upwards [hd.continuousAt (Units.isOpen.mem_nhds hp.isUnit)] with t ht
    change J t * (t • ((J t)⁻¹ * K)) = _
    rw [mul_smul_comm,← mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ht),one_mul]
  have he := ((hd.mul hf.hasDerivAt).congr_of_eventuallyEq hh.symm).unique ((hasDerivAt_id s).smul_const K)
  rw [one_smul] at he
  have h₁ : J s * deriv f s = K - (K-H) * f s := eq_sub_of_add_eq' he
  have ht := congrArg ((J s)⁻¹ * ·) h₁
  dsimp only at ht
  rw [← mul_assoc,nonsing_inv_mul _ (unitdet hp),one_mul,mul_sub,← mul_assoc,mul_sub] at ht
  change deriv f s = right s H K - (right s H K - left s H K) * (s • right s H K) at ht
  have hu := (test_cancel (interpolate h k hs)).1
  have h₂ : deriv f s = left s H K * right s H K := by
    rw [← hu,sub_mul,one_mul,smul_mul_assoc,← mul_smul_comm,← ht]
  rw [← h₂]
  exact hf.hasDerivAt

theorem derivative_time (h : H.PosDef) (k : K.PosDef) (hs : s ∈ Icc 0 1) (A B : Mat r) :
    HasDerivAt (fun t => timeValue t H K A B) (timeRate s H K A B) s := by
  have ht := (derivative_time_aux h k hs).const_mul (B*B - A*A)
  have hh := (realTrace r).hasFDerivAt.comp_hasDerivAt s ht
  unfold timeRate
  rw [mul_assoc]
  exact hh

theorem continuous_rate {E : Type*} [TopologicalSpace E] {x : E} {s : E → ℝ} {H K A B : E → Mat r}
    (ht : ContinuousAt s x) (hh : ContinuousAt H x) (hk : ContinuousAt K x)
    (ha : ContinuousAt A x) (hb : ContinuousAt B x)
    (hs : s x ∈ Icc 0 1) (h : (H x).PosDef) (k : (K x).PosDef) :
    ContinuousAt (fun y => timeRate (s y) (H y) (K y) (A y) (B y)) x := by
  let J := fun y => blend (s y) (K y) (H y)
  have hj : ContinuousAt J x := (ht.smul hk).add ((continuousAt_const.sub ht).smul hh)
  have hp : (J x).PosDef := blend_pos k h hs
  have hi : ContinuousAt Inv.inv (J x) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (unitdet hp).ne_zero
  have hu := hi.comp hj
  have hG := ((((hb.mul hb).sub (ha.mul ha)).mul (hu.mul hh)).mul (hu.mul hk))
  exact (realTrace r).continuous.continuousAt.comp hG

theorem integral_rate (h : H.PosDef) (k : K.PosDef) (A B : Mat r) :
    (∫ s in Ioc (0:ℝ) 1, timeRate s H K A B) = (B*B).trace.re - (A*A).trace.re := by
  have hc : ContinuousOn (fun s => timeRate s H K A B) (Icc (0:ℝ) 1) :=
    fun _ hs => (continuous_rate continuousAt_id continuousAt_const continuousAt_const
      continuousAt_const continuousAt_const hs h k).continuousWithinAt
  have hl : (0:ℝ) ≤ 1 := zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (ht : t ∈ uIcc (0:ℝ) 1) => derivative_time h k ((uIcc_of_le hl) ▸ ht) A B)
    (hc.intervalIntegrable_of_Icc hl)
  simpa only [intervalIntegral.integral_of_le hl,time_zero,time_one H A B k,sub_zero] using he

end
end ZilberPink.Energy.Dirichlet.Comparison
