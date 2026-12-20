import ZilberPink.ConjugateBelyiLogs
import ZilberPink.BelyiFibers
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Logarithmic ends after a nonconstant polynomial substitution
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Filter Set BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {q : Polynomial ℂ}

private def inverted (q : Polynomial ℂ) (z : ℂ) := z^q.natDegree / q.reverse.eval z

private theorem inverted_eq (q : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    inverted q z = (q.eval z⁻¹)⁻¹ := by
  letI := invertibleOfNonzero (inv_ne_zero hz)
  have he := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ q
  rw [invOf_eq_inv,inv_inv] at he
  change q.reverse.eval z * z⁻¹^q.natDegree = q.eval z⁻¹ at he
  rw [← he,_root_.mul_inv_rev,inv_pow,inv_inv,inverted,div_eq_mul_inv]

private theorem inverted_pull (q : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) (h : inverted q z ≠ 0) :
    pull (inverted q) (atInfinity A) z = atInfinity (pull q.eval A) z := by
  have he : inverted q =ᶠ[𝓝 z] fun t => (q.eval t⁻¹)⁻¹ :=
    (eventually_ne_nhds hz).mono fun _ ht => inverted_eq _ ht
  have hn : q.eval z⁻¹ ≠ 0 := by intro hq;rw [inverted_eq q hz,hq,_root_.inv_zero] at h;exact h rfl
  have hd := (hasDerivAt_inv hn).comp z ((q.hasDerivAt z⁻¹).comp z (hasDerivAt_inv hz))
  have hu : deriv (inverted q) z = -((q.eval z⁻¹)^2)⁻¹ * (q.derivative.eval z⁻¹ * -(z^2)⁻¹) := by
    exact he.deriv_eq.trans hd.deriv
  unfold pull atInfinity
  rw [hu,inverted_eq q hz,inv_inv,smul_smul,smul_smul,(q.hasDerivAt z⁻¹).deriv]
  congr 1
  generalize q.eval z⁻¹ = c at hn ⊢
  field_simp

private theorem infinity_polynomial (h : LogFrameAt (atInfinity A) 0) (hq : 0 < q.natDegree) :
    LogFrameAt (atInfinity (pull q.eval A)) 0 := by
  have hn : q.reverse.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse,Polynomial.leadingCoeff_ne_zero]
    exact Polynomial.ne_zero_of_natDegree_gt hq
  have ht : AnalyticAt ℂ q.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have hf : AnalyticAt ℂ (inverted q) 0 := (analyticAt_id.fun_pow _).fun_div ht hn
  have h₀ : inverted q 0 = 0 := by rw [inverted,zero_pow hq.ne',zero_div]
  have hh : ∀ᶠ z in 𝓝[≠] (0:ℂ), inverted q z ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,(ht.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz hq
    exact div_ne_zero (pow_ne_zero _ hz) hq
  have he : LogFrameAt (atInfinity A) (inverted q 0) := by rwa [h₀]
  apply (he.ramified hf (by rwa [h₀])).congr_off
  filter_upwards [self_mem_nhdsWithin,hh] with z hz hh
  exact inverted_pull _ hz hh

theorem LogarithmicEnds.polynomial_pull (h : LogarithmicEnds Q A) (ha : AnalyticOnNhd ℂ A (punctured Q))
    (hq : 0 < q.natDegree) : LogarithmicEnds P (pull q.eval A) := by
  refine ⟨fun z _ => ?_,infinity_polynomial h.infinite hq⟩
  have ht : LogFrameAt A (q.eval z) := by
    by_cases he : q.eval z ∈ Q
    · exact h.finite _ he
    exact .of_analytic (ha _ he)
  have hn : q ≠ Polynomial.C (q.eval z) := by intro he;rw [he,Polynomial.natDegree_C] at hq;omega
  have he : (q.eval ⁻¹' {q.eval z}).Finite := by
    rw [Polynomial.preimage_eval_singleton hn]
    exact Polynomial.rootSet_finite _ _
  apply ht.ramified (analyticAt_id.aeval_polynomial q)
  exact nhdsNE_le_cofinite z he.compl_mem_cofinite

end
end ZilberPink.Fuchsian
