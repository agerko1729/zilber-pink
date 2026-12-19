import ZilberPink.GramVolumeOrbit
import ZilberPink.GramVolumeBridge

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory Energy.Hermitian GramField GramLeak RiemannCover
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] [Fintype G] (D : ArithmeticFrame.Deck M G)

theorem overhead_bound {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          overhead ρ X Y ≤ r*((1+Fintype.card G)*Real.log 2/2 + L*Real.sqrt (H.total (flat D).base/r)) := by
  obtain ⟨L,hL,ht⟩ := orbit_cost D hV hW
  refine ⟨L,hL,fun r ρ H hI X Y hx hy => ?_⟩
  have he (E : ℝ) : Real.sqrt (r*E) = r*Real.sqrt (E/r) := by
    by_cases h : r = 0
    · simp [h]
    have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [show (r:ℝ)*E=(r:ℝ)^2*(E/r) by field_simp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  have hh := ht r ρ H hI X Y hx hy
  rw [he] at hh
  unfold overhead
  rw [Fintype.card_fin]
  linarith only [hh]

theorem ordinary_bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Matrix I J ℂ) {L : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ Real.exp L) :
    logVol T ≤ Fintype.card I*(L+Real.log 2/2) := by
  have hp := positive_bound _ (Real.one_le_exp_iff.mpr hL) hT
  rw [Real.log_exp] at hp
  linarith only [logVol_le_positive T,hp]

theorem ordinary_growth {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (T : Matrix I J ℂ) {B R : ℝ} {k : ℕ} (hB : 1 ≤ B) (hR : 1 ≤ R) (hT : ‖T‖ ≤ B*R^k) :
    logVol T ≤ Fintype.card I*(Real.log B + k*Real.log R + Real.log 2/2) := by
  apply ordinary_bound T (add_nonneg (Real.log_nonneg hB) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hR)))
  rwa [Real.exp_add,← Real.log_pow,Real.exp_log (by positivity),Real.exp_log (by positivity)]

end
end ZilberPink.GramVolume
