import ZilberPink.ACFConstruction
import ZilberPink.ABWPolynomial

/-!
# Invariant-subspace detection from marker comparison

The transport, hot-marker and cold-row inputs are
arithmetic assumptions. The finite subgroup and
parameter choices used to apply them are explicit.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Filter

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

variable {I u A} {m : ℕ → ℕ}

theorem MarkerComparison.detection (hc : MarkerComparison I u A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i) ∧ 2^(m i) ≤ 2*u i) : InvariantDetection I u m A := by
  intro F J Δ hF hΔ hl
  by_contra he
  obtain ⟨t,M,hc⟩ := hc F J hF
  obtain ⟨W⟩ := obstruction_of_failure hu hm hF (hΔ.mono fun _ hi => hi.2) hl he t M
  obtain ⟨L⟩ := hc W.s W.h W.N W.grows W.width W.shortFrame W.Δ W.T W.g W.stable W.orbit_count
  exact W.incompatible L

theorem clog_bounds (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(Nat.clog 2 (u i)) ∧ 2^(Nat.clog 2 (u i)) ≤ 2*u i := by
  filter_upwards [hu.eventually (eventually_gt_atTop 1)] with i hi
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hp := Nat.clog_pos (by decide : 1 < 2) hi
  have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hi
  rw [show Nat.clog 2 (u i) = (Nat.clog 2 (u i)).pred + 1 from (Nat.succ_pred_eq_of_pos hp).symm,pow_succ']
  exact Nat.mul_le_mul_left _ ht.le

theorem MarkerComparison.clog_detection (hc : MarkerComparison I u A) (hu : Tendsto u (I : Filter ℕ) atTop) :
    InvariantDetection I u (fun i => Nat.clog 2 (u i)) A := hc.detection hu (clog_bounds hu)

theorem raised_detection_of_markers
    (hc : ∀ w, Tendsto w (I : Filter ℕ) atTop → Subpower I u w → MarkerComparison I w A) :
    DetectionAtRaisedScales I u A := by
  intro w hw hu
  exact ⟨_,(clog_bounds hw).mono fun _ ht => ht.1,(hc w hw hu).clog_detection hw⟩

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
