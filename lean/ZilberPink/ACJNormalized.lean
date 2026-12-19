import ZilberPink.ACJConditional
import ZilberPink.ACJSignal

/-!
# Normalizing the two conditional entropies

Any positive normalization which grows faster than the
number of real copies suffices. In particular the number
of copies times the logarithm of the marking parameter
works as soon as the width parameter tends to infinity.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Readings Filter
open scoped Topology

variable {q : ℕ} {I : Ultrafilter ℕ} {J : ℕ → Finset (Fin q)} {s h b : ℕ → ℕ}

def entropyGap (ρ : ℕ → ℝ) (x y : Reading J h b) (i : ℕ) : ℝ :=
  (conditional (x i) (y i) + conditional (y i) (x i)) / ρ i

theorem Similar.entropy {ρ : ℕ → ℝ} {x y : Reading J h b} (he : Similar I J h b x y)
    (hp : ∀ᶠ i in (I : Filter ℕ), 0 ≤ ρ i)
    (hg : Tendsto (fun i => (b i:ℝ) / ρ i) (I : Filter ℕ) (𝓝 0)) :
    Tendsto (entropyGap ρ x y) (I : Filter ℕ) (𝓝 0) := by
  have ht : Tendsto (fun i => (b i:ℝ) / ρ i * (2*q*Real.log 5)) (I : Filter ℕ) (𝓝 0) := by
    simpa using hg.mul_const (2*q*Real.log 5)
  refine squeeze_zero' ?_ ?_ ht
  · exact hp.mono fun i hi => div_nonneg (add_nonneg (conditional_nonneg _ _) (conditional_nonneg _ _)) hi
  filter_upwards [he,hp] with i hi hp'
  have hw := add_le_add hi.1.conditional_pow hi.2.conditional_pow
  refine (div_le_div_of_nonneg_right hw hp').trans_eq ?_
  push_cast
  ring

theorem copies_normalized (hs : Tendsto s (I : Filter ℕ) atTop) (hb : ∀ᶠ i in (I : Filter ℕ), 0 < b i) :
    Tendsto (fun i => (b i:ℝ) / ((b i:ℝ) * Real.log (parameter q (s i)))) (I : Filter ℕ) (𝓝 0) := by
  have ht : Tendsto (fun i => (s i:ℝ)) (I : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hs
  have hc : 0 < (2*(q:ℝ)^2+1)*Real.log 2 := by positivity
  have hm : Tendsto (fun i => Real.log (parameter q (s i))) (I : Filter ℕ) atTop := by
    refine (ht.const_mul_atTop hc).congr' (Eventually.of_forall fun i => ?_)
    simp only [parameter,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  refine (tendsto_inv_atTop_zero.comp hm).congr' ?_
  filter_upwards [hb] with i hi
  change (Real.log (parameter q (s i)))⁻¹ = (b i:ℝ) / ((b i:ℝ) * Real.log (parameter q (s i)))
  rw [div_eq_mul_inv,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hi.ne'),mul_one]

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
