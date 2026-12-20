import ZilberPink.HodgeResidueGrowth
import ZilberPink.ACQPlane
import ZilberPink.ACXEnds

/-! Power bounds in a rescaled puncture coordinate. -/

namespace ZilberPink.Fuchsian

open Filter Matrix Coordinates Coordinates.HodgeMinors
open scoped Topology Matrix.Norms.Frobenius

variable {d : ℕ} {p : ℂ} {A B : ℂ → Mat d}

theorem PowerBoundAt.congr (h : PowerBoundAt A p) (he : A =ᶠ[𝓝[≠] p] B) : PowerBoundAt B p := by
  obtain ⟨n,C,hC⟩ := h
  refine ⟨n,C,?_⟩
  filter_upwards [hC,he] with z hz he
  rwa [← he]

theorem phase_scaled_at (L : Mat d) (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    let F := fun z => phase L (logCoord ((z-p)/a))
    PowerBoundAt F p ∧ PowerBoundAt (fun z => (F z)⁻¹) p := by
  let b := fun z => (z-p)/a
  let F := fun z => phase L (logCoord (b z))
  have ht : Tendsto b (𝓝[≠] p) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : ContinuousAt b p := (continuousAt_id.sub continuousAt_const).div_const _
      simpa only [show b p = 0 by simp [b]] using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_ne_zero (sub_ne_zero.mpr hz) ha
  obtain ⟨n,hn⟩ := Residue.phase_sector L
  obtain ⟨C,_,hC⟩ := hn 1
  have he : ∀ᶠ z in 𝓝[≠] p, ‖z-p‖^n * (‖F z‖ + ‖(F z)⁻¹‖) ≤ ‖a‖^n*C := by
    filter_upwards [ht.eventually (logCoord_im.eventually (eventually_ge_atTop 0)),self_mem_nhdsWithin] with z hz hn
    have h := hC (logCoord (b z)) (logCoord_re _) hz
    have hne : b z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hn) ha
    rw [exp_turn_logCoord hne] at h
    have hh : ‖z-p‖ = ‖a‖ * ‖b z‖ := by rw [← norm_mul,show a*b z = z-p from mul_div_cancel₀ _ ha]
    rw [hh,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine ⟨⟨n,‖a‖^n*C,?_⟩,⟨n,‖a‖^n*C,?_⟩⟩
  · exact he.mono fun z hz => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)).trans hz
  exact he.mono fun z hz => (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)).trans hz

end ZilberPink.Fuchsian
