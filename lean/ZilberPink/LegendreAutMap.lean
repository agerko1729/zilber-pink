import ZilberPink.LegendreAutTransport

/-!
# Transport of an elliptic comparison in differential coordinates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet

/-- The map in the fundamental frames of periods and their first derivatives. -/
def deRhamMap (x y : ℂ) (T : Mat 2) : Mat 2 :=
  (PlaneGraph.frame y y)⁻¹ * T * PlaneGraph.frame x x

namespace PlaneGraph.MatchCurve

variable (C : MatchCurve)

def betti : Mat 2 := C.U⁻¹*C.T

theorem det_betti : C.betti.det ≠ 0 := by
  unfold betti
  rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero C.hU) C.hT

theorem betti_matches :
    ∀ᶠ t in 𝓝 0, Matches C.betti ((Patch.pick C.x).value (C.x+t)) ((Patch.pick (C.y 0)).value (C.y t)) := by
  have he : ∀ᶠ t in 𝓝 0, wedge (along C.betti C.z t) (along 1 C.y t) = 0 := by
    filter_upwards [C.eqn] with t ht
    have hh := wedge_mul C.U⁻¹ (along C.T C.z t) (along C.U C.y t)
    change wedge (along C.T C.z t) (along C.U C.y t) = 0 at ht
    rw [ht,mul_zero] at hh
    simpa only [along,betti,← mul_assoc,Matrix.nonsing_inv_mul C.U (isUnit_iff_ne_zero.mpr C.hU)] using hh
  simpa only [z,add_zero] using (wedge_iff C.analytic_z C.analytic C.hz C.hy C.betti).mp he

theorem deRham_eq : deRhamMap C.x (C.y 0) C.betti = (C.B 0)⁻¹ * C.A 0 := by
  simp only [deRhamMap,betti,A,B,along,z,add_zero,Matrix.mul_inv_rev,mul_assoc]

theorem conjugate_map {D : MatchCurve} {σ : ℂ ≃+* ℂ} (h : ConjugateODE σ C.state D.state) :
    σ.toRingHom.mapMatrix (deRhamMap C.x (C.y 0) C.betti) = deRhamMap D.x (D.y 0) D.betti := by
  let φ : Mat 2 →+* Mat 2 := σ.toRingHom.mapMatrix
  have ha : φ (C.A 0) = D.A 0 := by
    ext i j
    exact h.start (.inr (.inl (i,j)))
  have hb : φ (C.B 0) = D.B 0 := by
    ext i j
    exact h.start (.inr (.inr (i,j)))
  have hi : (D.B 0)⁻¹ = φ (C.B 0)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [← hb,← map_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr C.det_B),map_one])
  rw [C.deRham_eq,D.deRham_eq,hi,← ha,← map_mul]

end PlaneGraph.MatchCurve
end
end ZilberPink.Legendre
