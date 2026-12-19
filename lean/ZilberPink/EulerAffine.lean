import ZilberPink.UpperChartsFuchsian
import ZilberPink.EulerSystem

/-!
# An affine elliptic parameter and its two finite poles
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open scoped Matrix.Norms.Frobenius
open AffineLine Fuchsian

def linearCoord (a b z : ℂ) := (z-a)/(b-a)

theorem affineSystem_eq {a b : ℂ} (h : a ≠ b) (z : ℂ) :
    (b-a)⁻¹ • eulerSystem 0 (linearCoord a b z) = affineSystem a b z := by
  have hn := sub_ne_zero.mpr h.symm
  have he : linearCoord a b z - 1 = (z-b)/(b-a) := by
    unfold linearCoord
    field_simp
    ring
  have hv (v : ℂ) : (b-a)⁻¹ * (v/(b-a))⁻¹ = v⁻¹ := by
    rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  rw [affineSystem,eulerSystem,sub_zero,zero_add,smul_add,smul_smul,smul_smul,he,linearCoord,hv,hv]

namespace Parameter

variable {P : Finset ℂ} (A : Parameter (model P)) {a b : ℂ}

def LinearEnds (a b : ℂ) : Prop := a ≠ b ∧ ∀ x, A.f x = linearCoord a b (coord x)

def affineRealization (h : A.LinearEnds a b) : Realization A.variation (affineSystem a b) where
  C i z := (eulerFrame (A.sheet i).sol (linearCoord a b z))⁻¹
  det x := by
    rw [← h.2 x,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (det_eulerFrame (A.det_frame (A.charts.covers x)) (A.nonzero x))
  equation x := by
    have hm := A.charts.covers x
    have hd := inverse_euler_derivative ((A.sheet x).analytic_solution hm) ((A.sheet x).ode_sol hm)
      (A.det_frame hm) (A.nonzero x) (A.ne_one x)
    have ht : HasDerivAt (linearCoord a b) (b-a)⁻¹ (coord x) := by
      simpa only [one_div,id_eq] using ((hasDerivAt_id (coord x)).sub_const a).div_const (b-a)
    rw [h.2 x] at hd
    have he := hd.scomp (coord x) ht
    rw [← smul_mul_assoc,affineSystem_eq h.1] at he
    exact he
  overlap x := by
    refine (A.charts.openPatch x x (A.charts.covers x)).mono fun y _ hy => ?_
    rw [← h.2 y]
    exact A.euler_overlap (A.charts.covers y) hy

theorem affineRealization_filtration (h : A.LinearEnds a b) (x : Space P) (p : ℤ) :
    (A.affineRealization h).filtration x p = step A.variation.label 1 p := by
  let T := eulerFrame (A.sheet x).sol (A.f x)
  have hd : T.det ≠ 0 := det_eulerFrame (A.det_frame (A.charts.covers x)) (A.nonzero x)
  change (eulerFrame (A.sheet x).sol (linearCoord a b (coord x)))⁻¹.mulVec '' step label (A.variation.H x x) p = _
  rw [← h.2 x,← A.euler_steps (A.charts.covers x),step,← columnSpace_mul]
  change step label (T⁻¹*T) p = step label 1 p
  rw [Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hd)]

end Parameter
end
end ZilberPink.Legendre
