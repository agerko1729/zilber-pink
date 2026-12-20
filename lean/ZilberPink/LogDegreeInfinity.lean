import ZilberPink.ACXEnds
import ZilberPink.ACXRational
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Vanishing order at infinity bounds the degree of an entire function
-/

namespace ZilberPink.Coordinates.LogDegree

open Filter Fuchsian Polynomial
open scoped Topology
noncomputable section

variable {f b : ℂ → ℂ} {m : ℤ}

def Leading (f : ℂ → ℂ) (m : ℤ) (b : ℂ → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[≠] (0:ℂ), f t⁻¹ = t^m * b t

theorem eval_reverse (p : Polynomial ℂ) {t : ℂ} (ht : t ≠ 0) :
    p.reverse.eval t = t^p.natDegree * p.eval t⁻¹ := by
  letI := invertibleOfNonzero (inv_ne_zero ht)
  have he := eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ p
  simp only [invOf_eq_inv,inv_inv,eval₂_id,inv_pow] at he
  rw [← he,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]

theorem Leading.poly_bound {p : Polynomial ℂ} (hn : p ≠ 0) (h : Leading p.eval m b)
    (hb : AnalyticAt ℂ b 0) : (p.natDegree:ℤ) ≤ -m := by
  by_contra! hu
  let n := ((p.natDegree:ℤ) + m).toNat
  have hn' : n ≠ 0 := by unfold n; omega
  have he : (n:ℤ) = (p.natDegree:ℤ)+m := by unfold n; omega
  have ha : AnalyticAt ℂ p.reverse.eval 0 := analyticAt_id.aeval_polynomial _
  have hh : ∀ᶠ t in 𝓝 (0:ℂ), p.reverse.eval t = t^n * b t := by
    apply (ha.frequently_eq_iff_eventually_eq ((analyticAt_id.pow n).mul hb)).mp
    apply Eventually.frequently
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
    change p.reverse.eval t = t^n * b t
    rw [eval_reverse p ht',ht,← mul_assoc,← zpow_natCast t p.natDegree,← zpow_add₀ ht',← he,zpow_natCast]
  have hz := hh.self_of_nhds
  rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse,zero_pow hn',zero_mul] at hz
  exact leadingCoeff_ne_zero.mpr hn hz

theorem Leading.polynomial (h : Leading f m b) (ha : ∀ z, AnalyticAt ℂ f z) (hb : AnalyticAt ℂ b 0) :
    ∃ p : Polynomial ℂ, f = p.eval ∧ (p ≠ 0 → (p.natDegree:ℤ) ≤ -m) := by
  have hm : MeromorphicAt (fun t : ℂ => f t⁻¹) 0 :=
    (((MeromorphicAt.id 0).zpow m).mul hb.meromorphicAt).congr (h.mono fun _ ht => ht.symm)
  obtain ⟨N,hN⟩ := rational_of_power_bounds (P := ∅) (fun z _ => ha z) (by simp)
    (powerBoundInfinity_of_inv (powerBoundAt_of_meromorphic hm))
  obtain ⟨p,hp⟩ := hN (ContinuousLinearMap.id ℂ ℂ)
  have he : f = p.eval := by
    funext z
    simpa only [ContinuousLinearMap.id_apply,poles,Finset.prod_empty,one_pow,div_one] using
      hp z (Finset.notMem_empty z)
  rw [he] at h
  exact ⟨p,he,fun hn => h.poly_bound hn hb⟩

theorem Leading.zero (h : Leading f m b) (ha : ∀ z, AnalyticAt ℂ f z) (hb : AnalyticAt ℂ b 0)
    (hm : 0 < m) : (∀ t, f t = 0) ∧ b 0 = 0 := by
  obtain ⟨p,he,hh⟩ := h.polynomial ha hb
  have hn : p = 0 := by
    by_contra hn
    have := hh hn
    omega
  have hz (t) : f t = 0 := by simp only [he,hn,eval_zero]
  refine ⟨hz,(hb.frequently_zero_iff_eventually_zero.mp ?_).self_of_nhds⟩
  apply Eventually.frequently
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  exact (mul_eq_zero.mp (ht.symm.trans (hz t⁻¹))).resolve_left (zpow_ne_zero _ ht')

end
end ZilberPink.Coordinates.LogDegree
