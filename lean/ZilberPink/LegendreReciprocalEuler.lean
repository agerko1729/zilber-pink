import ZilberPink.LegendreReciprocalCurve
import ZilberPink.EulerPairs

/-!
# Pullback of the Euler system by the reciprocal transformation

Its finite poles are 1/2, 2 and -1. The last pole comes
from infinity and has residue minus the sum of the other two.
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Filter Coordinates AffineLine Fuchsian
open scoped Matrix.Norms.Frobenius Topology
noncomputable section

theorem derivative_F {z : ℂ} (hz : z ∉ poles) : HasDerivAt F (3/(z+1)^2) z := by
  have h := (((hasDerivAt_id z).const_mul 2).sub_const 1).div ((hasDerivAt_id z).add_const 1) (denom_F hz)
  apply h.congr_deriv
  simp only [id_eq]
  ring

def rightSystem (z : ℂ) := affineSystem (1/2) 2 z + (z-(-1))⁻¹ • (-(residueZero+residueOne))

theorem rightSystem_eq {z : ℂ} (hz : z ∉ poles) : (3/(z+1)^2) • eulerSystem 0 (F z) = rightSystem z := by
  have hd := denom_F hz
  have hp := (avoids hz).2.2.2.1
  have hq := (avoids hz).2.2.2.2
  have ha : F z = 2*(z-1/2)/(z+1) := by unfold F; ring
  have hb : F z-1 = (z-2)/(z+1) := by unfold F; field_simp; ring
  have hr : 3/(z+1)^2 * (F z)⁻¹ = (z-1/2)⁻¹ - (z+1)⁻¹ := by
    have h : z*2-1 ≠ 0 := by intro h; apply hp; linear_combination h/2
    rw [ha]
    field_simp [sub_ne_zero.mpr hp]
    ring
  have hs : 3/(z+1)^2 * (F z-1)⁻¹ = (z-2)⁻¹ - (z+1)⁻¹ := by
    rw [hb]
    field_simp [sub_ne_zero.mpr hq]
    ring
  rw [eulerSystem,sub_zero,zero_add,smul_add,smul_smul,smul_smul,hr,hs,rightSystem,affineSystem,sub_neg_eq_add,
    sub_smul,sub_smul,smul_neg,smul_add]
  abel

theorem left_ends : left.LinearEnds 0 1 := ⟨zero_ne_one,fun x => by
  change coord x = linearCoord 0 1 (coord x)
  simp [linearCoord]⟩

def leftRealization : Realization left.variation (affineSystem 0 1) := left.affineRealization left_ends

def rightRealization : Realization right.variation rightSystem where
  C i z := (eulerFrame (right.sheet i).sol (F z))⁻¹
  det x := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (det_eulerFrame (right.det_frame (right.charts.covers x)) (right.nonzero x))
  equation x := by
    have hm := right.charts.covers x
    have hd := inverse_euler_derivative ((right.sheet x).analytic_solution hm) ((right.sheet x).ode_sol hm)
      (right.det_frame hm) (right.nonzero x) (right.ne_one x)
    rw [show right.f x = F (coord x) from rfl] at hd
    have he := hd.scomp (coord x) (derivative_F (coord_notMem x))
    rw [← smul_mul_assoc,rightSystem_eq (coord_notMem x)] at he
    exact he
  overlap x := (right.charts.openPatch x x (right.charts.covers x)).mono fun y _ hy =>
    right.euler_overlap (right.charts.covers y) hy

theorem rightRealization_filtration (x : Line) (p : ℤ) :
    rightRealization.filtration x p = step right.variation.label 1 p := by
  let T := eulerFrame (right.sheet x).sol (right.f x)
  have hd : T.det ≠ 0 := det_eulerFrame (right.det_frame (right.charts.covers x)) (right.nonzero x)
  change T⁻¹.mulVec '' step UpperCharts.label (right.variation.H x x) p = _
  rw [← right.euler_steps (right.charts.covers x),step,← columnSpace_mul]
  change step UpperCharts.label (T⁻¹*T) p = step UpperCharts.label 1 p
  rw [Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hd)]

end
end ZilberPink.Legendre.Reciprocal
