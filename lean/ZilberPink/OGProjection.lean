import ZilberPink.PeriodFrame
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Analytic equations for the span of a frame

A left inverse at the center suffices. It gives a
varying projection whose kernel is the span.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

variable {d r k h : ℕ}

theorem product_analytic {B : Coordinates.Vec d → Matrix (Fin r) (Fin k) ℂ}
    {C : Coordinates.Vec d → Matrix (Fin k) (Fin h) ℂ}
    (hb : ∀ i j, AnalyticAt ℂ (fun x => B x i j) 0)
    (hc : ∀ i j, AnalyticAt ℂ (fun x => C x i j) 0) (i j) :
    AnalyticAt ℂ (fun x => (B x * C x) i j) 0 := by
  exact Finset.analyticAt_fun_sum Finset.univ fun l _ => (hb i l).mul (hc l j)

theorem analytic_projection {B : Coordinates.Vec d → Matrix (Fin r) (Fin h) ℂ}
    (hb : ∀ i j, AnalyticAt ℂ (fun x => B x i j) 0)
    (hi : LinearIndependent ℂ (B 0).col) :
    ∃ D : Coordinates.Vec d → Matrix (Fin r) (Fin r) ℂ,
      (∀ i j, AnalyticAt ℂ (fun x => D x i j) 0) ∧
        ∀ᶠ x in 𝓝 0, (D x).mulVecLin.ker = (B x).mulVecLin.range := by
  obtain ⟨L, hL⟩ := (B 0).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr hi))
  let P := LinearMap.toMatrix' L
  let A := fun x => P * B x
  have he : A 0 = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [show A 0 = LinearMap.toMatrix' L * B 0 from rfl, ← mulVec_mulVec, one_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact DFunLike.congr_fun hL v
  have hp (i j) : AnalyticAt ℂ (fun _ : Coordinates.Vec d => P i j) 0 := analyticAt_const
  have ha (i j) : AnalyticAt ℂ (fun x => A x i j) 0 := product_analytic hp hb i j
  have hd : (A 0).det ≠ 0 := by rw [he, det_one]; exact one_ne_zero
  let C := fun x => (A x)⁻¹ * P
  have hc (i j) : AnalyticAt ℂ (fun x => C x i j) 0 :=
    product_analytic (Coordinates.analytic_inverse_frame ha hd) hp i j
  refine ⟨fun x => 1 - B x * C x, fun i j => analyticAt_const.sub (product_analytic hb hc i j), ?_⟩
  filter_upwards [(Coordinates.analytic_det_frame ha).continuousAt.eventually_ne hd] with x hx
  have hh : C x * B x = 1 := by
    rw [show C x = (A x)⁻¹ * P from rfl, Matrix.mul_assoc]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx)
  ext v
  change (1 - B x * C x).mulVec v = 0 ↔ ∃ w, (B x).mulVec w = v
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
  refine ⟨fun hv => ⟨_, hv.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rw [mulVec_mulVec w, hh, one_mulVec]

end ZilberPink.OrbitDescent.Jet
