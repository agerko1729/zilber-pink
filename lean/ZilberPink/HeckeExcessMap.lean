import ZilberPink.CorrespondencePointGraph
import ZilberPink.CorrespondenceRankMatch

/-!
# Boundary circles of fractional linear maps
-/

namespace ZilberPink.Legendre.HeckeExcess

open Function Set Coordinates
noncomputable section
variable {T U : Mat 2} {x y z : ℂ}

def den (T : Mat 2) (z : ℂ) := T 1 0 * z + T 1 1
def run (T : Mat 2) (z : ℂ) := (T 0 0 * z + T 0 1) / den T z

theorem run_eq (h : Matches T x y) (ht : T.det ≠ 0) : run T x = y :=
  (div_eq_iff (h.denom_ne ht)).mpr h

theorem run_matches (h : den T x ≠ 0) : Matches T x (run T x) :=
  (div_mul_cancel₀ _ h).symm

theorem regular (h : den T x ≠ 0) : AnalyticAt ℂ (run T) x :=
  ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) h

theorem inv_det (h : T.det ≠ 0) : T⁻¹.det ≠ 0 :=
  (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr h)).ne_zero

theorem poles (h : T.det ≠ 0) : {z | den T z = 0}.Finite := by
  by_cases hz : T 1 0 = 0
  · have ht : T 1 1 ≠ 0 := fun hh => h (by simp [Matrix.det_fin_two,hz,hh])
    simp [den,hz,ht]
  refine (finite_singleton (-T 1 1 / T 1 0)).subset fun x hx => ?_
  exact (eq_div_iff hz).mpr (by change T 1 0*x+T 1 1 = 0 at hx;linear_combination hx)

def RealMap (T : Mat 2) : Prop := ∀ z : ℂ, z.im = 0 → (run T z).im = 0

private def probe (T : Mat 2) (k : Fin 2) (f : ℂ → ℝ) : Polynomial ℝ :=
  Polynomial.C (f (T k 0)) * Polynomial.X + Polynomial.C (f (T k 1))

private def test (T : Mat 2) :=
  probe T 0 Complex.im * probe T 1 Complex.re - probe T 0 Complex.re * probe T 1 Complex.im

private theorem test_eq (h : z.im = 0) :
    (run T z).im = (test T).eval z.re / Complex.normSq (den T z) := by
  simp [run,Complex.div_im,test,probe,den,Complex.mul_im,Complex.mul_re,h,sub_div]

theorem finite_real (h : ¬ RealMap T) :
    {z | z.im = 0 ∧ den T z ≠ 0 ∧ (run T z).im = 0}.Finite := by
  have hn : test T ≠ 0 := fun he => h (fun z hz => by simp [test_eq hz,he])
  refine ((Polynomial.finite_setOf_isRoot hn).image (fun x : ℝ => (x:ℂ))).subset ?_
  rintro z ⟨hz,hd,he⟩
  refine ⟨z.re,?_,Complex.ext rfl hz.symm⟩
  rw [test_eq hz] at he
  exact (div_eq_zero_iff.mp he).resolve_right (Complex.normSq_pos.mpr hd).ne'

theorem common_boundary (hT : T.det ≠ 0) (hU : U.det ≠ 0) (h : ¬ RealMap (U*T⁻¹)) :
    {z | den T z ≠ 0 ∧ den U z ≠ 0 ∧ (run T z).im = 0 ∧ (run U z).im = 0}.Finite := by
  have hd : (U*T⁻¹).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero hU (inv_det hT)
  refine ((finite_real h).image (run T⁻¹)).subset ?_
  rintro z ⟨ht,hu,hz,hw⟩
  have ha := (run_matches ht).inverse
  have hb := (run_matches hu).compose ha
  exact ⟨run T z,⟨hz,hb.denom_ne hd,by rwa [run_eq hb hd]⟩,run_eq ha (inv_det hT)⟩

end
end ZilberPink.Legendre.HeckeExcess
