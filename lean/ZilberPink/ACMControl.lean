import ZilberPink.ACJCalibration
import ZilberPink.ACMCost
import ZilberPink.ACMProduct

/-!
# Comparison of normalized defects along an ultrafilter

Control permits a fixed multiplicative constant and
a vanishing additive error on the sequence in question.
In particular it preserves vanishing of a defect.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

namespace Packet

open Readings Filter
open scoped Topology

variable {q : ℕ} (I : Ultrafilter ℕ) (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))
    (s h b : ℕ → ℕ) (t : ℕ) (Δ : Subgroups q)

abbrev Cost (q : ℕ) := Subgroups q → ℕ → ℝ

abbrev Vanishes (x : ℕ → ℝ) : Prop := Tendsto x (I : Filter ℕ) (𝓝 0)

def Controlled (x y : ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (e : ℕ → ℝ), Vanishes I e ∧ ∀ᶠ i in (I : Filter ℕ), ‖x i‖ ≤ C * ‖y i‖ + e i

variable {I}

theorem Controlled.vanishes {x y : ℕ → ℝ} (h : Controlled I x y) (hy : Vanishes I y) : Vanishes I x := by
  obtain ⟨C,e,he,hh⟩ := h
  apply squeeze_zero_norm' hh
  simpa only [norm_zero,mul_zero,zero_add] using (hy.norm.const_mul C).add he

theorem not_vanishes_of_const {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ i in (I : Filter ℕ), x i = c) : ¬ Vanishes I x := by
  intro hz
  have he : Tendsto x (I : Filter ℕ) (𝓝 c) := tendsto_const_nhds.congr' (h.mono fun _ hi => hi.symm)
  exact hc (tendsto_nhds_unique he hz)

def scale (q : ℕ) (s b : ℕ → ℕ) (i : ℕ) := Scalar.scale q (s i) (b i)

theorem scale_positive {s b : ℕ → ℕ} (hs : Tendsto s (I : Filter ℕ) atTop)
    (hb : ∀ᶠ i in (I : Filter ℕ), 0 < b i) : ∀ᶠ i in (I : Filter ℕ), 0 < scale q s b i := by
  filter_upwards [hb,hs.eventually (eventually_gt_atTop 0)] with i hi ht
  exact Scalar.scale_pos _ hi ht

end Packet

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
