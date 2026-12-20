import ZilberPink.SchneiderJetEstimate

/-! Extrapolation from approximate high-order zeros in a periodic quotient. -/

namespace ZilberPink.Schneider

open Filter RatioLog CauchyJet
open scoped Topology
noncomputable section

theorem cleared_jets {p q f g : ℂ → ℂ} {m A B J V S T : ℕ} {ρ : ℝ}
    (R : Room m A J V S T) (hc : B+m*(2*T+1) ≤ A) (hρ : ρ ≤ 1) (hi : ρ⁻¹ ≤ b m)
    (hf : DiskBound f (16*S) (b A)) (hg : DiskBound g (16*S) (b B))
    (hn : ∀ z, ‖z‖ ≤ ρ → 1 ≤ b B*‖g z‖)
    (he : ∀ i : ℕ, i < S → shift f i =ᶠ[𝓝 0] fun z => shift g i z * p z)
    (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (hd : DiskBound (fun z => p z - q z) ρ (b B*(b V)⁻¹))
    (hz : ∀ r < 2*T, coefficient q r = 0) (r : ℕ) (hr : r ≤ 2*T+1) :
    ‖coefficient q r‖ ≤ b A*(b V)⁻¹ + b A*(b A / b (S*T)) := by
  have hS : 1 ≤ (S:ℝ) := by exact_mod_cast R.nodes
  have ha := b_pos A
  have hv := b_pos V
  have hB : b B ≤ b A := b_mono (by omega)
  have hcost (k : ℕ) (hk : k ≤ 2*T+1) := (Nat.add_le_add_left (Nat.mul_le_mul_left m hk) B).trans hc
  have hj (i : ℕ) (his : i < S) (k : ℕ) (hk : k < 2*T) :
      ‖coefficient (shift f i) k‖ ≤ b A*b A*(b V)⁻¹ := by
    have hb := shifted hg (z:=(i:ℂ)) hd.pos (by
      rw [Complex.norm_natCast];linarith only [hρ,hS,show (i:ℝ) ≤ S by exact_mod_cast his.le])
    have ha' := hb.analytic 0 (by simpa using hd.pos.le)
    rw [coefficient_eq (he i his),coefficient_cancel ha' hp hq (fun j hj => hz j (hj.trans_lt hk))]
    have h : DiskBound (fun z => shift g i z * (p z - q z)) ρ (b B*(b A*(b V)⁻¹)) := by
      refine ⟨hd.pos,fun z hh => (hb.analytic z hh).mul (hd.analytic z hh),fun z hh => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (hb.bound z hh)
        ((hd.bound z hh).trans (mul_le_mul_of_nonneg_right hB (by positivity))) (norm_nonneg _) (b_pos B).le
    rw [mul_assoc]
    exact coefficient_cost h (by positivity) hi (hcost k (by omega))
  have hF := extrapolate R.nodes (b_one A) (inv_pos.mpr (b_pos J)) R.pole hf
    (fun i h₁ k h₂ => (hj i h₁ k h₂).trans R.jet_error) R.paid
  have hq' := quotient_bound (disk_mono hF hd.pos (by linarith) le_rfl)
    (disk_mono hg hd.pos (by linarith) le_rfl) hn
  have hm : (fun z => f z / g z) =ᶠ[𝓝 0] p := by
    filter_upwards [he 0 R.nodes,Metric.ball_mem_nhds 0 hd.pos] with z hez hzn
    have h : g z ≠ 0 := by
      intro h'
      have hk := hn z (mem_ball_zero_iff.mp hzn).le
      norm_num [h'] at hk
    simp only [shift,Nat.cast_zero,zero_add] at hez
    simp only [hez,mul_div_cancel_left₀ _ h]
  have h₁ : ‖coefficient p r‖ ≤ b A*(b A / b (S*T)) := by
    rw [← coefficient_eq hm]
    exact coefficient_cost hq' (div_nonneg ha.le (b_pos _).le) hi (hcost r hr)
  have h₂ := coefficient_cost hd (by positivity) hi (hcost r hr)
  rw [coefficient_sub hp hq] at h₂
  have hh := norm_sub_le (coefficient p r) (coefficient p r - coefficient q r)
  rw [sub_sub_cancel] at hh
  linarith

end
end ZilberPink.Schneider
