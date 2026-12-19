import ZilberPink.ABMScale

/-!
# Separation bounds logarithmic depth

For each half-plane coordinate it suffices to have one
test with a nonzero value decreasing at least exponentially
in the imaginary part. The bounded argument condition
controls the real part.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Precision Separation MvPolynomial
noncomputable section

variable {X : Type} [TopologicalSpace X] {n k : ℕ} (M : ProjectiveModel X n)

/-- Decay in a bounded strip, tested at one point. -/
def SectorDecay (u : ℕ) (R δ : ℝ) (y : X) (z : Vec k) : Prop :=
  ∀ i, |(z i).re| ≤ R ∧ ∃ j, M.rep y j ≠ 0 ∧ ∃ q ∈ tests (Fin n) u,
    eval (M.chart j y) q ≠ 0 ∧ ‖eval (M.chart j y) q‖ ≤ Real.exp (R-δ*(z i).im)

variable {M} {Z : Subvariety X} {y : X} {z : Vec k} {u : ℕ} {A R δ : ℝ}

theorem SeparatedTests.sector_depth (hy : M.SeparatedTests Z u A y)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hd : 0 < δ) (hz : ∀ i, 0 ≤ (z i).im)
    (ht : M.SectorDecay u R δ y z) : ‖z‖ ≤ R + (A+R)/δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨hr,j,hj,q,hq,hn,he⟩ := ht i
  have hn' : q ∉ M.chartIdeal j (Z : Set X) :=
    fun h => hn ((M.mem_chartIdeal _ _ _).mp h _ hy.1 hj)
  have h := Real.exp_le_exp.mp ((hy.2 j hj q hq hn').trans he)
  have hi : (z i).im ≤ (A+R)/δ := (le_div_iff₀ hd).mpr (by linarith only [h])
  have hb := Complex.norm_le_abs_re_add_abs_im (z i)
  rw [abs_of_nonneg (hz i)] at hb
  exact hb.trans (add_le_add hr hi)

theorem SeparatedTests.sector_power {c : ℕ} (hy : M.SeparatedTests Z u ((u:ℝ)^c) y)
    (hR : 0 ≤ R) (hd : 0 < δ) (hz : ∀ i, 1 ≤ (z i).im)
    (ht : M.SectorDecay u R δ y z) (hu : (1+R)*(1+1/δ) ≤ (u:ℝ)) :
    1+‖z‖ ≤ (u:ℝ)^(c+1) := by
  have h₀ : 1 ≤ (u:ℝ) := le_trans (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right hR) (le_add_of_nonneg_right (by positivity))) hu
  have hb : 1 ≤ (u:ℝ)^c := one_le_pow₀ h₀
  have h := hy.sector_depth (by positivity) hR hd (fun i => zero_le_one.trans (hz i)) ht
  calc
    _ ≤ (1+R) + ((u:ℝ)^c+R)/δ := by linarith only [h]
    _ ≤ (1+R)*(u:ℝ)^c + ((u:ℝ)^c+R*(u:ℝ)^c)/δ := by
      apply add_le_add (le_mul_of_one_le_right (by positivity) hb)
      gcongr
      exact le_mul_of_one_le_right hR hb
    _ = (u:ℝ)^c * ((1+R)*(1+1/δ)) := by ring
    _ ≤ (u:ℝ)^(c+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left hu (by positivity)

end
end ZilberPink.Coordinates.ProjectiveModel
