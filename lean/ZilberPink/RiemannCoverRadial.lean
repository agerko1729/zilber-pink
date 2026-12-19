import ZilberPink.RiemannCoverField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {f g : Ω → ℂ}

def cut (x : ℝ) := Real.smoothTransition (2 - 2*x)

theorem smooth_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem cut_one {x : ℝ} (h : x ≤ 1/2) : cut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_zero {x : ℝ} (h : 1 ≤ x) : cut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_nonpos (x : ℝ) : deriv cut x ≤ 0 := by
  have h : Antitone cut := fun a b hab => Real.smoothTransition.monotone (by linarith)
  exact h.deriv_nonpos

theorem cut_neg : ∃ t ∈ Ioo (0:ℝ) 1, deriv cut t < 0 := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope cut zero_lt_one smooth_cut.continuous.continuousOn
    (smooth_cut.differentiable (by simp)).differentiableOn
  refine ⟨t,ht,?_⟩
  rw [he,cut_zero le_rfl,cut_one (by norm_num)]
  norm_num

theorem cut_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, |deriv cut x| ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth_cut.continuous_deriv (by simp)).continuousOn
  exact ⟨max 0 M,le_max_left _ _,fun x hx => (hM x hx).trans (le_max_right _ _)⟩

def argument (a : ℂ) (r : ℝ) (z : ℂ) := (r^2)⁻¹ * ‖z-a‖^2

def radial (a : ℂ) (r : ℝ) (z : ℂ) : ℂ := cut (argument a r z)

theorem smooth_argument (a : ℂ) (r : ℝ) : ContDiff ℝ ∞ (argument a r) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem smooth_radial (a : ℂ) (r : ℝ) : ContDiff ℝ ∞ (radial a r) :=
  Complex.ofRealCLM.contDiff.comp (smooth_cut.comp (smooth_argument a r))

theorem radial_one (a : ℂ) (r : ℝ) : radial a r =ᶠ[𝓝 a] fun _ => 1 := by
  have h : argument a r a < 1/2 := by simp [argument]
  filter_upwards [(smooth_argument a r).continuous.continuousAt.eventually (gt_mem_nhds h)] with z hz
  simp only [radial,cut_one hz.le,Complex.ofReal_one]

theorem W_radial (a : ℂ) (r : ℝ) (z : ℂ) :
    Dirichlet.W plus (radial a r) z = (↑(2 * (r^2)⁻¹ * deriv cut (argument a r z)) : ℂ) * (z-a) := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a).norm_sq).const_smul (r^2)⁻¹
  have hc := (smooth_cut.differentiable (by simp) (argument a r z)).hasDerivAt
  have ha := Complex.ofRealCLM.hasFDerivAt.comp z (hc.hasFDerivAt.comp z hd)
  have he (v : ℂ) : Dirichlet.D v (radial a r) z =
      (↑((r^2)⁻¹ * (2 * inner ℝ (z-a) v) * deriv cut (argument a r z)) : ℂ) := by
    change fderiv ℝ (Complex.ofRealCLM ∘ (cut ∘ argument a r)) z v = _
    rw [ha.fderiv]
    change (↑((r^2)⁻¹ * (2 • inner ℝ (z-a) v) * deriv cut (argument a r z)) : ℂ) = _
    rw [two_smul,two_mul]
  change Dirichlet.D 1 (radial a r) z + Complex.I * Dirichlet.D Complex.I (radial a r) z = _
  rw [he,he]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end
end ZilberPink.RiemannCover
