import ZilberPink.YDAdjacent

/-!
# Stability of the disk oscillation bound under local scalar approximation
-/

namespace ZilberPink.Energy.Disk

open MeasureTheory

variable (D : Disk) {f g : ℂ → ℝ} {E : ℝ}

noncomputable def deviation (f : ℂ → ℝ) : ℝ :=
  ∫ t, |f t - (∫ u, f u ∂D.prob)| ∂D.prob

theorem deviation_le (hf : Integrable f D.prob) (hg : Integrable g D.prob) :
    D.deviation f ≤ D.deviation g + 2 * ∫ z, |f z - g z| ∂D.prob := by
  let a := ∫ u, f u ∂D.prob
  let b := ∫ u, g u ∂D.prob
  have hi : Integrable (fun z => |f z - g z|) D.prob := (hf.sub hg).abs
  have hj : Integrable (fun z => |g z - b|) D.prob := (hg.sub (integrable_const _)).abs
  have hk : Integrable (fun z => |f z - a|) D.prob := (hf.sub (integrable_const _)).abs
  have hm : |a - b| ≤ ∫ z, |f z - g z| ∂D.prob := by
    unfold a b
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have hh : (∫ z, |f z - a| ∂D.prob) ≤ ∫ z, |f z - g z| + |g z - b| + |a - b| ∂D.prob := by
    refine integral_mono hk ((hi.add hj).add (integrable_const _)) (fun z => ?_)
    exact (abs_sub_le (f z) b a).trans (add_le_add (abs_sub_le (f z) (g z) b) (abs_sub_comm ..).le)
  have hsum : Integrable (fun z => |f z - g z| + |g z - b|) D.prob := hi.add hj
  rw [integral_add hsum (integrable_const _), integral_add hi hj] at hh
  have hc : (∫ _ : ℂ, |a - b| ∂D.prob) = |a - b| := by simp
  rw [hc] at hh
  change (∫ z, |f z - a| ∂D.prob) ≤ (∫ z, |g z - b| ∂D.prob) + 2 * ∫ z, |f z - g z| ∂D.prob
  linarith only [hh, hm]

/-- A bound on the relaxed scalar Dirichlet integral.
Convergence is only required in the mean on this disk. -/
def LocallyApproximated (f : ℂ → ℝ) (E : ℝ) : Prop :=
  Integrable f D.prob ∧ ∀ ε : ℝ, 0 < ε → ∃ g : ℂ → ℝ,
    ((∀ z ∈ D.region, ContDiffAt ℝ 1 g z) ∨ ∃ K, LipschitzOnWith K g D.region) ∧
    (∫ z, |f z - g z| ∂D.prob) ≤ ε ∧
    Real.sqrt (∫ z in D.region, ‖fderiv ℝ g z‖ ^ 2) ≤ Real.sqrt E + ε

theorem deviation_approximated (h : D.LocallyApproximated f E) : D.deviation f ≤ 8 * Real.sqrt E := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, he, hq⟩ := h.2 (ε / 10) (by positivity)
  have hi : Integrable g D.prob ∧
      D.deviation g ≤ 8 * Real.sqrt (∫ z in D.region, ‖fderiv ℝ g z‖ ^ 2) := by
    rcases hg with hg | ⟨_, hg⟩
    · exact ⟨D.integrable fun _ hz => (hg _ hz).continuousAt.continuousWithinAt, D.poincare hg⟩
    exact ⟨D.integrable hg.continuousOn, D.poincare_lipschitzOn hg⟩
  linarith only [D.deviation_le h.1 hi.1, hi.2, he, hq]

end ZilberPink.Energy.Disk
