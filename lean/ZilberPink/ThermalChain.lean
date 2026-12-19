import ZilberPink.ThermalBit
import Mathlib.Analysis.SpecificLimits.Basic

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

/-- Numerical inputs on a finite box. The three prices are the means at
infinity, above two, and the sum of the remaining norm bounds. The last
sequence starts at the output and records geometric values during recovery. -/
structure BitChain (g τ : ℝ) (n : ℕ) where
  arch : ℕ → ℝ
  dyadic : ℕ → ℝ
  rest : ℕ → ℝ
  undo : ℕ → ℝ
  arch_step : ∀ i < n, arch (i+1) ≤ arch i + g*Real.log 2 - (τ/2)*Real.log 2
  dyadic_step : ∀ i < n, dyadic (i+1) ≤ dyadic i + 2*soft g τ + τ*Real.log 2
  rest_step : ∀ i < n, rest (i+1) ≤ rest i
  product_bound : 2*undo 0 ≤ arch n + dyadic n + rest n
  undo_step : ∀ i < n, undo (i+1) ≤ undo i + g*Real.log 2

private theorem steps (A : ℕ → ℝ) (c : ℝ) (n : ℕ) (h : ∀ i < n, A (i+1) ≤ A i + c) :
    A n ≤ A 0 + n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have he := h n (Nat.lt_succ_self n)
    rw [Nat.cast_add,Nat.cast_one]
    linarith

/-- Two sets of places of total weight one are subject to recovery. -/
theorem BitChain.estimate {g τ : ℝ} {n : ℕ} (U : BitChain g τ n) (hg : 0 < g) :
    2*U.undo n ≤ U.arch 0 + U.dyadic 0 + U.rest 0 +
      n*((4*g-τ/2)*Real.log 2 + g*Real.log (Real.cosh (τ*Real.log 2/g))) := by
  have ha := steps U.arch ((g-τ/2)*Real.log 2) n (fun i hi => by linarith only [U.arch_step i hi])
  have hb := steps U.dyadic (2*soft g τ + τ*Real.log 2) n (fun i hi => by linarith only [U.dyadic_step i hi])
  have hr := steps U.rest 0 n (fun i hi => by simpa only [add_zero] using U.rest_step i hi)
  have hu := steps U.undo (g*Real.log 2) n U.undo_step
  rw [soft_value g τ hg] at hb
  linarith only [ha,hb,hr,hu,U.product_bound]

/-- Displaced price and initial local measurements per copy.
The logarithmic dimension is per copy, on one side. -/
structure Boxes (g τ L A W : ℝ) where
  copies : ℕ → ℕ
  pos : ∀ n, 0 < copies n
  matched : ℕ → ℕ
  missed : ℕ → ℕ
  match_limit : Tendsto (fun n => (matched n:ℝ) / copies n) atTop (𝓝 (L / Real.log 2))
  miss_limit : Tendsto (fun n => (missed n:ℝ) / copies n) atTop (𝓝 0)
  chain : ∀ n, BitChain g τ (matched n)
  initial : ∀ n, (chain n).arch 0 + (chain n).dyadic 0 + (chain n).rest 0 ≤ copies n * A
  transport : ∀ n, copies n * W ≤ (chain n).undo (matched n) + 2*missed n*g*Real.log 2

theorem Boxes.bridge {g τ L A W : ℝ} (B : Boxes g τ L A W) (hg : 0 < g) (hL : 0 ≤ L) (H : ℝ) :
    τ/2*L - 2*(H + 2*g*L - W) - Real.log 2/(2*g)*τ^2*L ≤ A - 2*H := by
  let c := (4*g-τ/2)*Real.log 2 + g*Real.log (Real.cosh (τ*Real.log 2/g))
  have ht (n : ℕ) : 2*W ≤ A + (B.matched n:ℝ)/(B.copies n)*c +
      (B.missed n:ℝ)/(B.copies n)*(4*g*Real.log 2) := by
    have hc : (0:ℝ) < B.copies n := Nat.cast_pos.mpr (B.pos n)
    have he := (B.chain n).estimate hg
    change 2*(B.chain n).undo (B.matched n) ≤ _ + B.matched n*c at he
    field_simp
    linarith only [he,B.initial n,B.transport n]
  have hl := ge_of_tendsto (((B.match_limit.mul_const c).const_add A).add
    (B.miss_limit.mul_const (4*g*Real.log 2))) (Eventually.of_forall ht)
  have he : L / Real.log 2 * c = (4*g-τ/2)*L + g*(L/Real.log 2)*Real.log (Real.cosh (τ*Real.log 2/g)) := by
    have h : 0 < Real.log 2 := by positivity
    unfold c
    field_simp
  rw [he] at hl
  linarith only [hl,loss_le g τ L hg hL]

end
end ZilberPink.Thermal
