import ZilberPink.NodeHeckeInvariant
import ZilberPink.FrameTaylorScaled
import ZilberPink.CMJetApprox

/-!
# Divisibility by seven of the nonconstant Eisenstein coefficients

A divided difference shifts the Taylor coefficients. This
compares analytic Taylor expansions with the recursive cusp
jets used for integral modular functions.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

open FrameTaylor UpperHalfPlane ModularForm EisensteinSeries

private theorem scaled_id (k : ℕ) : scaled 1 id k = if k = 1 then 1 else 0 := by
  unfold scaled OrbitDescent.Jet.coeff
  rw [iteratedDeriv_id]
  by_cases h : k = 1 <;> simp [h]

theorem coeff_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    scaled 1 (dslope f 0) k = scaled 1 f (k+1) := by
  let g := dslope f 0
  have hg := analytic_dslope hf
  have he : f = fun t => f 0 + id t * g t := by
    funext t
    have h := sub_smul_dslope f 0 t
    simp only [sub_zero,smul_eq_mul] at h
    change f t = f 0 + t * dslope f 0 t
    rw [h]
    ring
  conv_rhs => rw [he]
  rw [scaled_add _ analyticAt_const (analyticAt_id.fun_mul hg),scaled_const,if_neg (by omega),zero_add,
    scaled_mul _ analyticAt_id hg]
  simp only [scaled_id,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_range,
    if_pos (by omega : 1 < k+1+1),Nat.add_sub_cancel]

theorem series_of_coeff {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hc : ∀ k, scaled 1 f k ∈ O) :
    Expansion (𝓝[≠] (0 : ℂ)) id f := by
  intro n
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    refine ⟨f 0,by simpa using hc 0,hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    refine (ih (analytic_dslope hf) (fun k => by rw [coeff_dslope hf]; exact hc _)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change dslope f 0 t = (f t - f 0) / t
    apply (eq_div_iff ht).mpr
    simpa only [sub_zero,smul_eq_mul,mul_comm] using sub_smul_dslope f 0 t

theorem eisen_coefficient {m : ℕ} (hm : m ≠ 0) : ∃ k : ℕ, scaled 1 eisenQ m = -504 * (k : ℂ) := by
  have he := E_qExpansion_coeff (k:=6) (by norm_num) ⟨3,rfl⟩ m
  rw [if_neg hm,show bernoulli 6 = 1 / 42 by decide +kernel] at he
  have h : scaled 1 eisenQ m = (qExpansion 1 E₆).coeff m := by
    simp [scaled,OrbitDescent.Jet.coeff,eisenQ,qExpansion_coeff,div_eq_mul_inv,mul_comm]
  rw [h]
  change (qExpansion 1 E₆).coeff m = _ at he
  rw [he]
  norm_num

def correction (u : ℂ) := (eisenQ u - 1) / 7

theorem correction_series : Expansion (𝓝[≠] (0 : ℂ)) id correction := by
  refine series_of_coeff ((eisenQ_analytic.sub analyticAt_const).div_const) ?_
  intro m
  by_cases hm : m = 0
  · simp [hm,correction,eisenQ_zero]
  obtain ⟨k,hk⟩ := eisen_coefficient hm
  rw [show correction = fun u => (7 : ℂ)⁻¹ * (eisenQ u + (-1)) from funext fun _ => by unfold correction; ring,
    scaled_const_mul,scaled_add 1 eisenQ_analytic analyticAt_const,scaled_const,if_neg hm,add_zero,hk]
  rw [show (7 : ℂ)⁻¹ * (-504 * (k:ℂ)) = -(72 * (k:ℂ)) by ring]
  exact O.neg_mem (O.mul_mem (O.natCast_mem 72) (O.natCast_mem k))

end
end ZilberPink.Legendre.CM.Node
