import ZilberPink.OJColumn

/-!
# Holomorphic extension of the interpolated columns

A holomorphic parameter with u(s) / s tending to one has
an analytic unit as this quotient. The exact Taylor remainder
then removes all apparent poles of the interpolated columns.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

noncomputable section

variable {l r h : ℕ} {a : Fin l → ℂ} {B : Frame r h} {u : ℂ → ℂ}

theorem scale_of_deriv (h : HasDerivAt u 1 0) (h₀ : u 0 = 0) : Scale u := by
  unfold Scale
  simpa only [zero_add,h₀,sub_zero,smul_eq_mul,inv_mul_eq_div] using h.tendsto_slope_zero

theorem Scale.factor (h : Scale u) (ha : AnalyticAt ℂ u 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ ∀ s, u s = s * V s := by
  have h₀ : u 0 = 0 := by
    have ht := h.mul (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
    have he : (fun s => u s / s * s) =ᶠ[𝓝[≠] 0] u := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ hs
    exact (tendsto_nhds_unique_of_eventuallyEq (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ht he.symm).trans (mul_zero _)
  obtain ⟨V,hV,he⟩ := ha.exists_eq_sum_add_pow_mul 1
  have hw (s) : u s = s * V s := by simpa [h₀] using he s
  refine ⟨V,hV,?_,hw⟩
  apply tendsto_nhds_unique_of_eventuallyEq (hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hw, mul_div_cancel_left₀ _ hs]

def extendedColumn (a : Fin l → ℂ) (u : ℂ → ℂ) (B : Frame r h) (s : ℂ) : Index l h → Index l r → ℂ :=
  if s = 0 then column B else sampledColumn a (u s) s B

theorem analytic_extendedColumn (ha : Function.Injective a) (hu : Scale u) (hau : AnalyticAt ℂ u 0)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) : AnalyticAt ℂ (extendedColumn a u B) 0 := by
  obtain ⟨V,hV,h₀,hv⟩ := hu.factor hau
  have hn : V 0 ≠ 0 := h₀.trans_ne one_ne_zero
  refine analyticAt_pi_iff.mpr fun k => analyticAt_pi_iff.mpr fun p => ?_
  let j := p.1
  let f := fun s => shifted B k s p.2
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mp (analytic_shifted hB k) _
  obtain ⟨R,hR,he⟩ := interpolate_remainder ha hf j
  have hh : AnalyticAt ℂ (fun s => (V s)⁻¹^j.val * (coeff f j + s^(l-j.val) * R s)) 0 :=
    ((hV.inv hn).pow _).mul (analyticAt_const.add ((analyticAt_id.pow _).mul hR))
  apply hh.congr
  filter_upwards [hV.continuousAt.eventually_ne hn] with s hs
  by_cases hz : s = 0
  · subst s
    simp only [extendedColumn, ite_true, h₀, inv_one, one_pow,
      zero_pow (by omega : l-j.val ≠ 0), zero_mul, add_zero, one_mul]
    rfl
  rw [extendedColumn, if_neg hz]
  change _ = interpolate a (u s) s f j
  rw [he s (u s) (by rw [hv]; exact mul_ne_zero hz hs)]
  have ht : s / u s = (V s)⁻¹ := by
    rw [hv, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  rw [ht]

end
end ZilberPink.OrbitDescent.Jet
