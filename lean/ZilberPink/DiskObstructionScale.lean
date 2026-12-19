import ZilberPink.LineApproxScale

/-!
# Exponents for polydisks with a varying scale
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Filter
open scoped Topology

private theorem log_small {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ k : ℝ in atTop, Real.log k ≤ k^ξ := by
  have hh := (isLittleO_log_rpow_atTop hξ).tendsto_div_nhds_zero.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with k hh hk
  exact (div_lt_one (Real.rpow_pos_of_pos hk _)).mp hh |>.le

theorem scales (n : ℕ) {r κ K η : ℝ} (hr : 0 < r) (hrκ : r < κ) (hK : κ ≤ K) (he : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ v : ℝ in atTop, ∀ k : ℝ, v^κ ≤ k → k ≤ v^K →
      1 ≤ Real.log k ∧ 4*((n:ℝ)+1) ≤ v^ξ ∧ 4*v^ξ ≤ v^η ∧
      128*(v^ξ + v^r) ≤ k^(1-ξ) ∧ 2*k*Real.log k / v^η ≤ k^(1-ξ)/32 := by
  have hκ := hr.trans hrκ
  have hK' := hκ.trans_le hK
  obtain ⟨ξ,hξ,hmin⟩ := exists_between (show 0 < min (min r η) (min ((κ-r)/κ) (η/(2*K))) by positivity)
  rcases lt_min_iff.mp hmin with ⟨h₁,h₂⟩
  rcases lt_min_iff.mp h₁ with ⟨hξr,hξη⟩
  rcases lt_min_iff.mp h₂ with ⟨h₁,h₂⟩
  have hr' : r < κ*(1-ξ) := by linarith [(lt_div_iff₀ hκ).mp h₁]
  have hη' : K*(2*ξ) < η := by linarith [(lt_div_iff₀ (show 0 < 2*K by positivity)).mp h₂]
  have hξ' : ξ < 1 := h₁.trans ((div_lt_one hκ).mpr (by linarith))
  refine ⟨ξ,hξ,hξ',?_⟩
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and (log_small hξ))
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop B),
    (tendsto_rpow_atTop hξ).eventually (eventually_ge_atTop (4*((n:ℝ)+1))),
    LineApprox.scale_loss 4 hξη,LineApprox.scale_loss 256 hr',LineApprox.scale_loss 64 hη']
    with v hv hvB h₀ h₁ h₂ h₃ k hk hk'
  have hv' : 0 < v := by linarith
  have hp : 0 < k := (Real.rpow_pos_of_pos hv' _).trans_le hk
  obtain ⟨hl,hl'⟩ := hB k (hvB.trans hk)
  have h₄ : 128*(v^ξ+v^r) ≤ k^(1-ξ) := calc
    _ ≤ 256*v^r := by linarith [Real.rpow_le_rpow_of_exponent_le hv hξr.le]
    _ ≤ v^(κ*(1-ξ)) := h₂
    _ ≤ _ := by rw [Real.rpow_mul hv'.le]; exact Real.rpow_le_rpow (by positivity) hk (by linarith)
  refine ⟨hl,h₀,h₁,h₄,?_⟩
  have h₅ : 64*k^ξ * Real.log k ≤ v^η := calc
    _ ≤ 64*k^ξ*k^ξ := by gcongr
    _ = 64*k^(2*ξ) := by rw [two_mul,Real.rpow_add hp,mul_assoc]
    _ ≤ 64*v^(K*(2*ξ)) := by rw [Real.rpow_mul hv'.le]; gcongr
    _ ≤ _ := h₃
  have heq : k^(1-ξ)*k^ξ = k := by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (Real.rpow_nonneg hp.le (1-ξ))
  rw [show k^(1-ξ)*(64*k^ξ * Real.log k) = 64*(k^(1-ξ)*k^ξ)*Real.log k by ring, heq] at h₆
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hv' _)).mpr
  linarith only [h₆]

end
end ZilberPink.Precision.DiskObstruction
