import ZilberPink.BBTSquareQuartic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Transverse branches of the shifted j-curve
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {s z : ℂ}

theorem near_parameter (hs : t s ≠ 0) : ∀ᶠ w in 𝓝 s, t w ≠ 0 :=
  (show ContinuousAt t s by unfold t; fun_prop).eventually_ne hs

def A (s : ℂ) := 2*s*(1-2/(t s)^2)
def B (s : ℂ) := 1+1/t s+8/(t s)^2

theorem analytic_row (hs : t s ≠ 0) : AnalyticAt ℂ row s := by
  have ht : AnalyticAt ℂ t s := by unfold t; fun_prop
  have hU : AnalyticAt ℂ U s := (ht.add analyticAt_const).add (analyticAt_const.div ht hs)
  have hV : AnalyticAt ℂ V s := (analyticAt_id.mul (ht.sub analyticAt_const)).div ht hs
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact analyticAt_const.mul (hU.add hV)
  · exact analyticAt_const.mul (hU.sub hV)

theorem deriv_row (hs : t s ≠ 0) : HasDerivAt row (pack (A s) (B s)) s := by
  have ht : HasDerivAt t (2*s) s := by
    convert! ((hasDerivAt_id s).pow 2).sub_const 4 using 1
    simp
  have hU : HasDerivAt U (A s) s := by
    convert! (ht.add_const 5).add ((hasDerivAt_const s (2:ℂ)).div ht hs) using 1
    unfold A
    ring
  have hV : HasDerivAt V (B s) s := by
    convert! ((hasDerivAt_id s).mul (ht.sub_const 1)).div ht hs using 1
    change B s = ((1*(t s-1)+s*(2*s))*t s-s*(t s-1)*(2*s))/(t s)^2
    unfold B
    field_simp
    unfold t
    ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hU.add hV).const_mul _
  · exact (hU.sub hV).const_mul _

private theorem cross_eq (hs : t s ≠ 0) (hz : t z ≠ 0) (he : row z = row s)
    (hr : RegularAt quartic (row s) 1) : A s * B z = A z * B s := by
  obtain ⟨w,hw⟩ := ModularSquare.collinear hr
  have h (y : ℂ) (hy : t y ≠ 0) (he : row y = row s) :
      ∃ a, A y = a * u w ∧ B y = a * v w := by
    obtain ⟨a,ha⟩ := hw row y _ he (deriv_row hy) ((near_parameter hy).mono fun _ h => row_mem h)
    refine ⟨a,?_,?_⟩
    · rw [← u_pack (A y) (B y),ha]
      simp only [u,Pi.smul_apply,smul_eq_mul]
      ring
    rw [← v_pack (A y) (B y),ha]
    simp only [v,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨a,ha,hb⟩ := h s hs rfl
  obtain ⟨b,hc,hd⟩ := h z hz he
  rw [ha,hb,hc,hd]
  ring

theorem not_regular_at_crossing (hs : t s = 1 ∨ t s = 4) : ¬ RegularAt quartic (row s) 1 := by
  intro hr
  have hn : s ≠ 0 := by rintro rfl; norm_num [t] at hs
  rcases hs with hs | hs
  · have hz : t (-s) = 1 := by simpa [t] using hs
    have he : row (-s) = row s := by simp [row,U,V,hs,hz]
    have hc := cross_eq (by norm_num [hs]) (by norm_num [hz]) he hr
    unfold A B at hc
    rw [hs,hz] at hc
    exact hn (by linear_combination -hc/40)
  let z := -3*s/4
  have hz : t z = 1/2 := by unfold t z; unfold t at hs; linear_combination 9/16*hs
  have he : row z = row s := by
    have ha : U z = U s := by norm_num [U,hz,hs]
    have hb : V z = V s := by rw [V,V,hz,hs]; unfold z; ring
    rw [row,row,ha,hb]
  have hc := cross_eq (by norm_num [hs]) (by norm_num [hz]) he hr
  unfold A B at hc
  rw [hs,hz] at hc
  unfold z at hc
  exact hn (by linear_combination 8/343*hc)

end
end ZilberPink.Legendre.ShiftPlane
