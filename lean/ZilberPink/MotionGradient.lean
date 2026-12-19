import ZilberPink.MotionAtlas
import ZilberPink.MotionCuspDisk

/-!
# Logarithmic gradient on a covering of a punctured plane
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut Hermitian Metric MeasureTheory

/-- An explicit cubic upper bound in the number of punctures.
No size or separation assumption on the moving punctures enters. -/
def gradientCost (q : ℕ) : ℝ := 1280000 * q * (12 + 16 * ((q:ℝ)^2+3))

theorem gradientCost_pos {q : ℕ} (hq : 0 < q) : 0 < gradientCost q := by
  unfold gradientCost
  positivity

theorem limitCost_le (q : ℕ) : 1280000 * limitCost (Fin q) ≤ gradientCost q := by
  have he : Fintype.card (Pair (Fin q)) ≤ q*q := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : Pair (Fin q) → Fin q × Fin q) Subtype.val_injective
  have hh : (Fintype.card (Pair (Fin q)):ℝ) ≤ (q:ℝ)^2 := by rw [pow_two]; exact_mod_cast he
  simp only [limitCost,cost,Fintype.card_fin,gradientCost]
  nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) q)]

variable {Y : Type*} [TopologicalSpace Y] {U : Set ℂ}
    {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}

variable {D : Punctures U Y} {q r : ℕ} (L : Markings D q r A e)

include L in
theorem Markings.gradient_disk (x : Ω) (hpos : 0 < e x) {T : ℂ → ℂ}
    (ha : T 0 = A.proj x) (hm : MapsTo T (ball 0 1) U) (hd : DifferentiableOn ℂ T (ball 0 1))
    (h₀ : deriv T 0 ≠ 0) :
    ‖A.diff (Real.log ∘ e) x‖ ≤ gradientCost q / ‖deriv T 0‖ := by
  letI := L.top
  letI := L.group
  letI : Nonempty (Fin q) := ⟨⟨0,L.npos⟩⟩
  have he := (L.energy x).eq_of_nhds
  simp only [comp_apply,(A.chart x).recover (A.mem x)] at he
  have hv : (Real.log ∘ e) ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)]
      fun t => Real.log (wholeEnergy (L.Z x t) (L.rep x)) := (L.energy x).fun_comp Real.log
  rw [PlaneAtlas.diff,hv.fderiv_eq]
  exact (D.log_energy_disk (L.p x) (L.label x) (L.center x) (L.at_center x)
    hm hd ha h₀ (L.base x) (L.local_motion x) (L.nonempty x) (he ▸ hpos)).trans
      (div_le_div_of_nonneg_right (limitCost_le q) (norm_nonneg _))

theorem Markings.gradient_cusp [MeasurableSpace Ω] {P : Finset ℂ}
    {D : Punctures (P : Set ℂ)ᶜ Y} (L : Markings D q r A e)
    (B : Cutoff.CuspScale P) (hp : ∀ x, 0 < e x) (μ : Measure Ω) :
    A.GradientBound μ e (fun t => gradientCost q * B.density t) := by
  refine fun _ _ => .of_forall fun x => ?_
  let i : Fin q := ⟨0,L.npos⟩
  have h : A.proj x ∉ P := L.center x i ▸ (D.proj (L.label x i)).property
  obtain ⟨T,hT,hm,hd,hv⟩ := B.exists_disk h
  have hh := L.gradient_disk x (hp x) hT hm hd (norm_pos_iff.mp (hv.symm ▸ B.speed_pos h))
  rwa [hv,div_eq_mul_inv] at hh

end
end ZilberPink.Energy.Motion
