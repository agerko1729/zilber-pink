import ZilberPink.YHInfimum
import ZilberPink.Energy.Words

/-!
# The short-word hypothesis in the character lifting criterion

N bounds the number of steps. The scale b is
the fiber height multiplier times one plus four
times the depth. The energy convention is the
integral of the squared tangent norms on the axes.
-/

namespace ZilberPink.Energy.Hermitian

open Set MeasureTheory

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U : Set ℂ} {S : Set F} {N b K e : ℝ}

noncomputable def traceConstant (r : ℕ) (K : ℝ) : ℝ := r + 512 * (r : ℝ) ^ 2 * K

theorem traceConstant_nonneg (r : ℕ) {K : ℝ} (hk : 0 ≤ K) : 0 ≤ traceConstant r K := by
  unfold traceConstant
  positivity

theorem BasedPaths.size (hp : BasedPaths X U S N) (hU : U ⊆ X.base)
    (C : Set (FlatMetric X ρ)) (hc : C.Nonempty) (hi : ∀ M ∈ C, IntegrableOn M.baseDensity U)
    (he : infEnergy C U ≤ e) (hb : 1 ≤ b) (hk : 0 ≤ K) (hn : 0 ≤ N) (hN : N ≤ K * b)
    (χ : F → ℤ) (hχ : ∀ a, (ρ a).trace = (χ a : ℂ))
    (w : List F) (hw : ∀ a ∈ w, a ∈ alphabet S) (hl : w.length ≤ 2 * r ^ 2) :
    Real.log (1 + |(χ w.prod : ℝ)|) ≤ traceConstant r K * b * (1 + Real.sqrt e) := by
  have hh := hp.traces hU hn C hc hi w hw
  rw [hχ, Complex.norm_intCast] at hh
  have hl' : (w.length : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hl
  have hlog : Real.log (1 + r) ≤ (r : ℝ) := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (r : ℝ))
  calc
    _ ≤ Real.log (1 + r) + w.length * (256 * N * Real.sqrt (infEnergy C U)) := hh
    _ ≤ r * b + 2 * (r : ℝ) ^ 2 * (256 * (K * b) * Real.sqrt e) := by
      refine add_le_add (hlog.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hb)) ?_
      gcongr
    _ ≤ traceConstant r K * b * (1 + Real.sqrt e) := by
      have h₁ : 0 ≤ (r : ℝ) * b * Real.sqrt e := by positivity
      have h₂ : 0 ≤ 512 * (r : ℝ) ^ 2 * K * b := by positivity
      unfold traceConstant
      linarith only [h₁, h₂]

end ZilberPink.Energy.Hermitian
