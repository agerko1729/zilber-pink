import ZilberPink.ACHBranch
import ZilberPink.ACHDiagonal

/-!
# Extension of a horizontal flag with unipotent shift
-/

namespace ZilberPink.Coordinates.HodgeMinors

open Filter Matrix Plucker NormedSpace PuncturedLine Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N : Mat r} {k : ℝ} {m : ℕ}

theorem eventually_disk : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ 0 ∧ ‖t‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with t ht hh
  exact ⟨ht,by simpa using hh⟩

variable (h : Halfplane w a Q H k m N)
include h

theorem Halfplane.diagonal : ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
    ∀ i, (weilForm w a Q (diskFrame H k m t) i i).re ≤ C * ‖logCoord t‖^d := by
  obtain ⟨C,n,hC⟩ := halfplane_diagonal h.horizontal
  let D := 2 + |(m:ℝ)/k| * ‖turn‖
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨C * (2*D)^n,n,by positivity,?_⟩
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  filter_upwards [eventually_disk,hL.large.eventually (eventually_ge_atTop 1)] with t ht hl i
  let z := logParameter k m (Complex.log t)
  have hz : 1 ≤ z.im := logParameter_height h.pos m (by rw [Complex.exp_log ht.1]; exact ht.2.le)
  change 1 ≤ ‖logCoord t‖ at hl
  have hh : 1 + ‖z‖ ≤ (2 * D) * ‖logCoord t‖ := calc
    _ ≤ D * (1 + ‖logCoord t‖) := logParameter_norm k m t
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hl hD]
  refine (hC z hz i).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) (by positivity)

theorem Halfplane.extension : ∃ F : ℂ → Mat r, AnalyticAt ℂ F 0 ∧ (F 0).det ≠ 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).det ≠ 0 ∧
      ∀ p, step a (phase N (-logCoord t) * F t) p = step a (diskFrame H k m t) p := by
  let T := diskFrame H k m
  let U := phase N ∘ logCoord
  have hu : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasBranch w a Q T U t ∧ Polarized w a Q (T t) ∧ (U t).det ≠ 0 := by
    filter_upwards [eventually_disk] with t ht
    have he : ‖Complex.exp (Complex.log t)‖ ≤ 1 := by rw [Complex.exp_log ht.1]; exact ht.2.le
    exact ⟨h.branch ht.1 ht.2,(h.horizontal _ (logParameter_mem h.pos m he)).1,phase_det _ _⟩
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  obtain ⟨C,n,hC,hb⟩ := h.diagonal
  have hf : LogPolynomial.Frame (fun _ z => phase N z * (formMatrix Q)⁻¹) :=
    (LogPolynomial.Frame.exp_nilpotent h.nilp).mul (LogPolynomial.Frame.analytic (fun _ _ => analyticAt_const))
  obtain ⟨D,l,hd⟩ := hf.polynomial_bound
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ i, (weilForm w a Q (T t) i i).re ≤ max C D * ‖logCoord t‖^(max n l)) ∧
      (∀ i j, ‖(U t * (formMatrix Q)⁻¹) i j‖ ≤ max C D * ‖logCoord t‖^(max n l)) := by
    filter_upwards [hb,hL.large.eventually (eventually_ge_atTop 1)] with t ht hl
    have hp : 0 ≤ max C (D:ℝ) := hC.trans (le_max_left _ _)
    exact ⟨fun i => (ht i).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ hl (le_max_left _ _)) (by positivity) hp),
      fun i j => (hd.self_of_nhds _ hl i j).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hl (le_max_right _ _)) (by positivity) hp)⟩
  obtain ⟨F,hF,h₀,he⟩ := flag_extension hL hu hh
  refine ⟨F,hF,h₀,?_⟩
  filter_upwards [he] with t ht
  refine ⟨ht.1,fun p => ?_⟩
  let A := phase N (-logCoord t)
  calc
    _ = A.mulVec '' step a (F t) p := columnSpace_mul ..
    _ = A.mulVec '' step a (U t * T t) p := by rw [ht.2 p]
    _ = step a (A * (U t * T t)) p := (columnSpace_mul ..).symm
    _ = _ := by rw [← mul_assoc,show A * U t = 1 from phase_neg_mul _ _,one_mul]

end
end ZilberPink.Coordinates.HodgeMinors
