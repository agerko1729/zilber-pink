import ZilberPink.CharacterTotalOrbit
import ZilberPink.AAHCharacter
import ZilberPink.ABGDigits

/-!
# Continuous reduction of the completed matrix trace
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Trace

theorem continuous_reduction (m : ℕ) : Continuous (PadicInt.toZModPow (p := 2) m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : ∀ᶠ y in 𝓝 x, PadicInt.toZModPow m y = PadicInt.toZModPow m x := by
    filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 2^(-(m:ℤ)) by positivity)] with y hy
    rw [DyadicOrbit.digit_eq,← Ideal.mem_span_singleton]
    apply (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp
    exact (show ‖y-x‖ < (2:ℝ)^(-(m:ℤ)) by simpa only [Metric.mem_ball,dist_eq_norm] using hy).le
  exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm h)

variable {X : Plane} {r : ℕ} (ρ : X.G →* Matrix (Fin r) (Fin r) ℤ)

def residueTrace (m : ℕ) := PadicInt.toZModPow (p := 2) m ∘ dyadicCharacter ρ

theorem residueTrace_eta (m : ℕ) (a : X.G) :
    residueTrace ρ m (eta X.G a) = ((ρ a).trace : ZMod (2^m)) := by
  rw [residueTrace,comp_apply,dyadicCharacter_eta,map_intCast]

theorem residueTrace_continuous (m : ℕ) : Continuous (residueTrace ρ m) :=
  (continuous_reduction m).comp (dyadicCharacter_continuous ρ)

end
end ZilberPink.Energy.Characters
