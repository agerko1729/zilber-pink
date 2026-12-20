import ZilberPink.SchneiderMargins
import ZilberPink.SchneiderNonzero

/-!
# Arithmetic propagation up to the stopping order
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open CauchyJet

variable {K : Type} [Field K] [NumberField K] {m k : ℕ} {D : Curve} {u : D.Center}
    {β : ℂ} {F : Seed K m} {σ : K →+* ℂ}

theorem Seed.Matches.no_propagation (hF : F.Matches σ D u.z β) (h : Scales m k)
    (hk : Module.finrank ℚ K ≤ k) (hw : ‖D.w‖ ≤ RatioLog.b m) (hβ : 0 < β.im)
    (he : ∀ (T : ℕ) (c : Grid (m^10) → ℤ), m^19 ≤ T → T ≤ m^66 →
      (∀ i, ‖(c i:ℂ)‖ ≤ RatioLog.b (seedCost m)) →
      (∀ r < 2*T, coefficient (D.signal u.z c β) r = 0) →
      ∀ r ≤ 2*T+1, RatioLog.b (budget m k T) * ‖coefficient (D.signal u.z c β) r‖ < 1) : False := by
  have ht := h.inc (by decide : 19 ≤ 66)
  have hs : 6*Module.finrank ℚ K*(2*m^19) < m^10*m^10 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)).trans_lt h.surplus
  obtain ⟨c,hc,hb,hc'⟩ := F.exists_auxiliary h.card (h.small (by omega)) hs
  change ∀ i, |c i| ≤ 2^(seedCost m) at hb
  have hb' (i) : ‖(c i:ℂ)‖ ≤ RatioLog.b (seedCost m) := by rw [Complex.norm_intCast,RatioLog.b]; exact_mod_cast hb i
  have hi (T : ℕ) (hT : m^19 ≤ T) : T ≤ m^66 → ∀ r < 2*T, coefficient (D.signal u.z c β) r = 0 := by
    induction T, hT using Nat.le_induction with
    | base => exact fun _ r hr => hF.vanish (hc' r hr)
    | succ T hT ih =>
      intro hT' r hr
      have hd : T ≤ m^66 := by omega
      have hr' : r ≤ 2*T+1 := by omega
      exact hF.zero_test hk hw h.card (h.small (by omega)) hb (h.test_le hT hr')
        (he T c hT hd hb' (ih hd) r hr')
  obtain ⟨r,hr,hne⟩ := u.nonzero_signal hβ hc
  have hu := hr.trans h.stopping
  have hp := h.pos ht
  exact hne (hi _ ht le_rfl _ (by omega))

end
end ZilberPink.Schneider
