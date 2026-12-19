import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# A strong maximum principle in a complex coordinate

Adding the real part of a local logarithm amounts, after
exponentiation, to multiplying by the norm of a holomorphic
function. Only the sum has to be locally constant.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Set Filter Metric
open scoped Topology

variable {u : ℂ → ℝ} {x : ℂ}

/-- Stability of the strong maximum principle under local
harmonic perturbations. -/
def MaximumGerm (u : ℂ → ℝ) (x : ℂ) : Prop :=
  ∀ b : ℂ → ℂ, AnalyticAt ℂ b x → IsLocalMax (fun z => u z + (b z).re) x →
    ∀ᶠ z in 𝓝 x, u z + (b z).re = u x + (b x).re

theorem MaximumGerm.weighted (hm : MaximumGerm u x) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g x) (hn : g x ≠ 0) {A : ℝ} (hA : 0 < A)
    (hx : IsLocalMax (fun z => Real.exp (A * u z) * ‖g z‖) x) :
    ∀ᶠ z in 𝓝 x, Real.exp (A * u z) * ‖g z‖ = Real.exp (A * u x) * ‖g x‖ := by
  let b := fun z => (↑(A⁻¹) : ℂ) * Complex.log (g z / g x)
  have hb : AnalyticAt ℂ b x := analyticAt_const.fun_mul
    ((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq (hg.div analyticAt_const hn) (div_self hn))
  have he (z : ℂ) (hz : g z ≠ 0) : Real.exp (A * (u z + (b z).re)) * ‖g x‖ =
      Real.exp (A * u z) * ‖g z‖ := by
    simp only [b, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
    rw [mul_add, mul_inv_cancel_left₀ hA.ne', Real.exp_add, Real.exp_log (norm_pos_iff.mpr (div_ne_zero hz hn)),
      norm_div, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
  have hne := hg.continuousAt.eventually_ne hn
  have hmax : IsLocalMax (fun z => u z + (b z).re) x := by
    filter_upwards [hx, hne] with z hx hn'
    change Real.exp (A * u z) * ‖g z‖ ≤ Real.exp (A * u x) * ‖g x‖ at hx
    rw [← he z hn', ← he x hn] at hx
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp (le_of_mul_le_mul_right hx (norm_pos_iff.mpr hn))) hA
  filter_upwards [hm b hb hmax, hne] with z hh hz
  rw [← he z hz, ← he x hn, hh]

/-- The inversion exchanging infinity with the chosen center
transports a harmonic test to a harmonic test. -/
theorem MaximumGerm.inverse (a : ℂ) (hx : x ≠ 0) (hm : MaximumGerm u (a + x⁻¹)) :
    MaximumGerm (fun z => u (a + z⁻¹)) x := by
  intro b hb hmax
  let f := fun z : ℂ => a + z⁻¹
  let g := fun z : ℂ => (z - a)⁻¹
  have hf : ContinuousAt f x := continuousAt_const.add (continuousAt_inv₀ hx)
  have hg : AnalyticAt ℂ g (f x) := (analyticAt_id.sub analyticAt_const).inv (by simp [f, hx])
  have hfg (z) : f (g z) = z := by simp [f, g]
  have hgf (z) : g (f z) = z := by simp [f, g]
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa only [hgf] using hg.continuousAt.tendsto
  have hh : IsLocalMax (fun z => u z + ((b ∘ g) z).re) (f x) := by
    filter_upwards [ht.eventually hmax] with z hz
    change u (f (g z)) + (b (g z)).re ≤ u (f x) + (b x).re at hz
    simpa only [hfg, Function.comp_apply, hgf] using hz
  have he := hm (b ∘ g) (hb.comp_of_eq hg (hgf x)) hh
  filter_upwards [hf.tendsto.eventually he] with z hz
  change u (f z) + (b (g (f z))).re = u (f x) + (b (g (f x))).re at hz
  rwa [hgf, hgf] at hz

/-- A continuous function on a disk with a positive maximum
and a zero at the center attains a maximum on its boundary
if every positive interior maximum is locally constant. -/
theorem exists_boundary_max {R : ℝ} {F : ℂ → ℝ} (hR : 0 < R) (hc : Continuous F)
    (h₀ : F 0 = 0) (hx : x ∈ closedBall 0 R) (hp : 0 < F x)
    (hm : ∀ y, 0 < F y → IsLocalMax F y → ∀ᶠ z in 𝓝 y, F z = F y) :
    ∃ z : ℂ, ‖z‖ = R ∧ F x ≤ F z := by
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hpos : 0 < F z := hp.trans_le (hmax hx)
  refine ⟨z, ?_, hmax hx⟩
  by_contra hn
  have hlt : z ∈ ball 0 R := by
    simpa using lt_of_le_of_ne (show ‖z‖ ≤ R by simpa using hz) hn
  let P := fun t : ball (0 : ℂ) R => F t.val = F z
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases he : F t.val = F z
    · have hh : IsLocalMax F t.val := by
        filter_upwards [isOpen_ball.mem_nhds t.property] with y hy
        exact (hmax (ball_subset_closedBall hy)).trans_eq he.symm
      have hv := hm _ (he.symm ▸ hpos) hh
      filter_upwards [(continuous_subtype_val.tendsto t).eventually hv] with u hu
      exact propext ⟨fun _ => he, fun _ => hu.trans he⟩
    filter_upwards [((hc.comp continuous_subtype_val).continuousAt (x := t)).eventually_ne he] with u hu
    exact propext ⟨fun h => (hu h).elim, fun h => (he h).elim⟩
  letI : PreconnectedSpace (ball (0 : ℂ) R) := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have h : P ⟨0, mem_ball_self hR⟩ := (hl.apply_eq_of_preconnectedSpace ⟨z, hlt⟩ ⟨0, mem_ball_self hR⟩) ▸ rfl
  exact hpos.ne (h₀.symm.trans h)

end ZilberPink.Coordinates.PuncturedLine
