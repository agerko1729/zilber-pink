import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import ZilberPink.RealArc
import ZilberPink.SplitAnalytic

/-!
# Complexification of the Hodge torus

In logarithmic coordinates, any two complex numbers occur as the
values at `I` of a pair of affine functions whose values on the real
axis are conjugate. The identity theorem therefore extends the
equations of the point group to the whole split torus.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (B : Mat r)

/-- The two independent parameters of the complexified Deligne torus. -/
noncomputable def splitOperator (u v : ℂ) : Mat r :=
  B * Matrix.diagonal (fun i => u ^ a i * v ^ (w - a i)) * B⁻¹

def splitTorus : Set (Mat r) :=
  {T | ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧ splitOperator w a B u v = T}

theorem hodgeTorus_le_splitTorus (hB : B.det ≠ 0) :
    hodgeTorus w a B ⊆ splitTorus w a B := by
  rintro T ⟨u, hu, h⟩
  exact ⟨u, star u, hu, by simpa using hu, ((torusOperator_iff w a B hB u T).mpr h).symm⟩

theorem splitOperator_det_ne (hB : B.det ≠ 0) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (splitOperator w a B u v).det ≠ 0 := by
  rw [splitOperator, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (zpow_ne_zero _ hu) (zpow_ne_zero _ hv)))
    (isUnit_iff_ne_zero.mp (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hB)))

theorem splitOperator_exp (u v : ℂ) (i j : Fin r) :
    splitOperator w a B (Complex.exp u) (Complex.exp v) i j =
      ∑ k, Complex.exp ((a k : ℂ) * u + ((w - a k : ℤ) : ℂ) * v) * (B i k * B⁻¹ k j) := by
  change SplitAnalytic.op a B (fun p => Complex.exp u ^ p * Complex.exp v ^ (w - p)) i j = _
  rw [SplitAnalytic.op_entry]
  simp only [Complex.exp_add, Complex.exp_int_mul]

theorem splitOperator_exp_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : E → ℂ} {x : E} (hu : AnalyticAt ℂ u x) (hv : AnalyticAt ℂ v x) (i j : Fin r) :
    AnalyticAt ℂ (fun t => splitOperator w a B (Complex.exp (u t)) (Complex.exp (v t)) i j)
      x := by
  simp_rw [splitOperator_exp]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (analyticAt_cexp.comp ((analyticAt_const.fun_mul hu).add
    (analyticAt_const.fun_mul hv))).fun_mul analyticAt_const

private theorem exists_line (u v : ℂ) :
    ∃ A D : ℂ, A + Complex.I * D = u ∧ star A + Complex.I * star D = v := by
  refine ⟨(u + star v) / 2, (u - star v) / (2 * Complex.I), ?_, ?_⟩
  · field_simp
    ring
  · simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, Complex.conj_conj,
      map_ofNat, Complex.conj_I]
    field_simp
    ring

/-- Real torus membership implies split torus membership in the point group. -/
theorem splitTorus_le_pointGroup (hB : B.det ≠ 0) :
    splitTorus w a B ⊆ pointGroup w a B := by
  rintro T ⟨u, v, hu, hv, rfl⟩
  obtain ⟨A, D, hU, hV⟩ := exists_line (Complex.log u) (Complex.log v)
  let f := fun t => splitOperator w a B (Complex.exp (A + t * D))
    (Complex.exp (star A + t * star D))
  have he : f Complex.I = splitOperator w a B u v := by
    simp only [f, hU, hV, Complex.exp_log hu, Complex.exp_log hv]
  have hr (t : ℝ) : f t ∈ pointGroup w a B := by
    have hc : Complex.exp (star A + (t : ℂ) * star D) = star (Complex.exp (A + (t : ℂ) * D)) := by
      simp only [Complex.star_def, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal]
    unfold f
    rw [hc]
    exact torus_le_pointGroup w a B (torusOperator_mem w a B hB (Complex.exp_ne_zero _))
  obtain ⟨E, hE⟩ := (rational_pointGroup w a B hB).equations
  rw [hE] at hr ⊢
  refine ⟨splitOperator_det_ne w a B hB hu hv, fun p hp => ?_⟩
  let entries (t : ℂ) (ij : Fin r × Fin r) := f t ij.1 ij.2
  have ha (ij : Fin r × Fin r) : AnalyticOnNhd ℂ (fun t => entries t ij) univ :=
    fun t _ => splitOperator_exp_analyticAt w a B
      (analyticAt_const.add (analyticAt_id.fun_mul analyticAt_const))
      (analyticAt_const.add (analyticAt_id.fun_mul analyticAt_const)) ij.1 ij.2
  have h := AnalyticOnNhd.aeval_mvPolynomial (f := entries) ha p
  simp only [MvPolynomial.aeval_def] at h
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => by simpa using hx)
  rw [← he]
  apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (0 : ℂ)) _ (mem_univ Complex.I)
  exact ht.frequently (Eventually.of_forall (fun t => (hr t).2 p hp)).frequently

end ZilberPink.Coordinates
