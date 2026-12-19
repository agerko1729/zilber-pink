import ZilberPink.ThermalRecovery
import ZilberPink.ThermalChain
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- Inheritance at infinity, integral contraction at the dyadic places,
and the arithmetic product inequality at the output of one box. -/
structure Measurements (μ : Measure X) (ν : Measure Y) (g τ : ℝ) (n : ℕ) where
  arch : ℕ → X → ℝ
  dyadic : ℕ → Y → ℝ
  normBudget : ℕ → ℝ
  recovery : ℕ → ℝ
  int_arch : ∀ i ≤ n, Integrable (arch i) μ
  int_dyadic : ∀ i ≤ n, Integrable (dyadic i) ν
  wire : ℕ → Y → Bit → Matrix Bit Bit ℤ → ℝ
  contraction : ∀ i < n, ∀ y a U T V, U*T*V ≠ 0 → wire i y a (U*T*V) ≤ wire i y a T
  direct_sum : ∀ i < n, ∀ y a, wire i y a !![1,0;0,2] ≤ soft g τ
  inheritance : ∀ i < n, ∀ x, arch (i+1) x ≤ arch i x + 2*(g/2 * Real.log 2) + τ*Real.log (Real.sqrt (1/2))
  insertion : ∀ i < n, ∀ y, dyadic (i+1) y ≤ dyadic i y + (∑ a, wire i y a sign) + τ*Real.log 2
  remaining : ∀ i < n, normBudget (i+1) ≤ normBudget i
  product : 0 ≤ (∫ x, arch n x - recovery 0 ∂μ) + (∫ y, dyadic n y - recovery 0 ∂ν) + normBudget n
  undo : ∀ i < n, recovery (i+1) ≤ recovery i + g*Real.log 2

private theorem shift_mean [IsProbabilityMeasure μ] {f h : X → ℝ} {a : ℝ}
    (hf : Integrable f μ) (hh : Integrable h μ) (he : ∀ x, f x ≤ h x + a) :
    (∫ x, f x ∂μ) ≤ (∫ x, h x ∂μ) + a := by
  have ht := integral_mono hf (hh.add (integrable_const a)) he
  rw [integral_add' hh (integrable_const a),integral_const,probReal_univ,one_smul] at ht
  exact ht

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g τ : ℝ} {n : ℕ}

def Measurements.chain (A : Measurements μ ν g τ n) : BitChain g τ n where
  arch i := ∫ x, A.arch i x ∂μ
  dyadic i := ∫ y, A.dyadic i y ∂ν
  rest := A.normBudget
  undo := A.recovery
  arch_step i hi := by
    have ht (x : X) : A.arch (i+1) x ≤ A.arch i x + (g-τ/2)*Real.log 2 := by
      have h := A.inheritance i hi x
      rw [log_norm_insert] at h
      linarith only [h]
    linarith only [shift_mean (A.int_arch _ hi) (A.int_arch _ hi.le) ht]
  dyadic_step i hi := by
    have ht (y : Y) : A.dyadic (i+1) y ≤ A.dyadic i y + (2*soft g τ + τ*Real.log 2) := by
      have hw (a : Bit) : A.wire i y a sign ≤ soft g τ :=
        (smith_price _ (A.contraction i hi y a)).le.trans (A.direct_sum i hi y a)
      have he := A.insertion i hi y
      rw [Fin.sum_univ_two] at he
      linarith only [he,hw 0,hw 1]
    linarith only [shift_mean (A.int_dyadic _ hi) (A.int_dyadic _ hi.le) ht]
  rest_step := A.remaining
  product_bound := by
    have ht := A.product
    rw [integral_sub (A.int_arch n le_rfl) (integrable_const _),
      integral_sub (A.int_dyadic n le_rfl) (integrable_const _)] at ht
    simp only [integral_const,probReal_univ,one_smul] at ht
    linarith only [ht]
  undo_step := A.undo

/-- Translation-invariance of the geometric price from equal translated
archimedean means and the comparisons at all positive temperatures. -/
theorem translation_invariant {H G c d : ℝ} {A : ℝ → ℝ}
    (h : ∀ t > (0:ℝ), H ≤ A t + t*c ∧ A t ≤ H + t*d)
    (k : ∀ t > (0:ℝ), G ≤ A t + t*c ∧ A t ≤ G + t*d) : H = G := by
  have hm (a b : ℝ) (ha : ∀ t > (0:ℝ), a ≤ A t+t*c) (hb : ∀ t > (0:ℝ), A t ≤ b+t*d) : a ≤ b := by
    apply le_of_forall_pos_le_add
    intro ε he
    let t := ε / (|c+d|+1)
    have ht : 0 < t := by unfold t; positivity
    have hu : t*(|c+d|+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [ht,hu,ha t ht,hb t ht,mul_le_mul_of_nonneg_left (le_abs_self (c+d)) ht.le]
  exact le_antisymm (hm _ _ (fun t ht => (h t ht).1) (fun t ht => (k t ht).2))
    (hm _ _ (fun t ht => (k t ht).1) (fun t ht => (h t ht).2))

end
end ZilberPink.Thermal
