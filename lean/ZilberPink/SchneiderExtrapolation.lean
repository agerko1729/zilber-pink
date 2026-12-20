import ZilberPink.SchneiderClearedJets
import ZilberPink.SchneiderPeriodicGrid

/-! Extrapolation for auxiliary polynomials in two elliptic functions,
uniform in the grid, arithmetic approximant and order of vanishing. -/

namespace ZilberPink.Schneider.Curve

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

theorem extrapolation (D : Curve) {u : ℂ} (hu : u ∉ D.L.lattice) :
    ∀ᶠ m : ℕ in atTop, ∀ (A J V S T L H : ℕ) (β : ℂ) (c : Grid L → ℤ),
      Room m A J V S T → m ≤ S → L*L ≤ 2^m →
      H + 100*m*(L+2*T+4) + 100*L*S^4 ≤ A →
      ‖β-D.tau‖ ≤ (b V)⁻¹ → (∀ i, ‖(c i:ℂ)‖ ≤ b H) →
      (∀ r < 2*T, coefficient (D.signal u c β) r = 0) →
      ∀ r ≤ 2*T+1, ‖coefficient (D.signal u c β) r‖ ≤ b A*(b V)⁻¹ + b A*(b A / b (S*T)) := by
  obtain ⟨s,hs,ht⟩ := D.periodic_grid hu
  obtain ⟨t,C,hp,hp',hC,h₁,h₂⟩ := D.line_disk_gap hu
  let ρ := min s t
  have hρ : 0 < ρ := lt_min hs hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp ht
  have he (a : ℝ) : ∀ᶠ m in atTop, a ≤ b m :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually (eventually_ge_atTop a)
  filter_upwards [eventually_ge_atTop n,he (2*C),he ρ⁻¹] with m hm hM hi A J V S T L H β c R hS hL hA hβ hc hz r hr
  let B := H+2*m*(L+1)+2*L*S^4
  have hcost : B + m*(2*T+1) ≤ A := by
    unfold B
    refine le_trans ?_ hA
    ring_nf
    omega
  have hF : b (H+m+2*L*S^4) ≤ b A := by
    apply b_mono
    refine le_trans ?_ hA
    ring_nf
    omega
  have hG : b (2*L*S^4) ≤ b B := b_mono (by unfold B;omega)
  obtain ⟨f,g,hf,hg,hh,hgerm⟩ := hn S (hm.trans hS) m L H c hL hc
  have hb := h₂ β (hβ.trans (inv_le_one_of_one_le₀ (b_one V)))
  have hd := D.signal_gap hC hM hL hc h₁ hb.1 (h₂ D.tau (by simp)).1 hb.2
  have hv := mul_le_mul (b_mono (show H+2*m*(L+1) ≤ B by unfold B;omega)) hβ (norm_nonneg _) (b_pos _).le
  exact cleared_jets R hcost ((min_le_right _ _).trans hp') hi
    (disk_mono hf hf.pos le_rfl hF) (disk_mono hg hg.pos le_rfl hG)
    (fun z h => (hh z (h.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
    hgerm (D.analytic_signal hu c D.tau) (D.analytic_signal hu c β)
    (disk_mono hd hρ (min_le_right _ _) hv) hz r hr

end
end ZilberPink.Schneider.Curve
