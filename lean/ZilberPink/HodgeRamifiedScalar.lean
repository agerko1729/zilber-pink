import ZilberPink.ACHColumns
import ZilberPink.CurveParameter

/-!
# Removing a common vanishing order from analytic coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace HodgeMinors

open ComplexGerms
open scoped Matrix.Norms.Elementwise

theorem eventually_of_power {m : ℕ} {P : ℂ → Prop} (hm : 0 < m)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), P (t^m)) : ∀ᶠ z in 𝓝[≠] (0:ℂ), P z := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  have he : map (fun t : ℂ => t^m) (𝓝 0) = 𝓝 0 :=
    map_nhds_parameter hm (p := id) analyticAt_id rfl (by simp)
  rw [← he,eventually_map]
  filter_upwards [h] with t ht hz
  exact ht (show t ≠ 0 from fun he => (show t^m ≠ 0 from hz) (by rw [he,zero_pow hm.ne']))

variable {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ}

theorem normalize_vanishing (hf : AnalyticAt ℂ f 0) (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0) :
    ∃ g : ℂ → ι → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ c : ℂ, c ≠ 0 ∧ g z = c • f z := by
  obtain ⟨n,g,hg,h₀,h⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro he
    obtain ⟨z,hz,he'⟩ := (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hz he')
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  simp only [sub_zero] at ht
  exact ⟨(t^n)⁻¹,inv_ne_zero (pow_ne_zero _ hn),by rw [ht,inv_smul_smul₀ (pow_ne_zero _ hn)]⟩

end HodgeMinors
end
end ZilberPink.Coordinates
