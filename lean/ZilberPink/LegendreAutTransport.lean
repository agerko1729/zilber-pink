import ZilberPink.LegendreAutSystem

/-!
# Realizing conjugate initial values by actual elliptic periods
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet
namespace PlaneGraph.MatchCurve

variable (σ : ℂ ≃+* ℂ)

private theorem off {x : ℂ} (h : x ∉ twice) : σ x ∉ twice := by
  simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or] at h ⊢
  exact ⟨(map_ne_zero σ).mpr h.1,fun e => h.2 (σ.injective (e.trans (map_one σ).symm))⟩

private theorem exists_marking {x : ℂ} (h : x ∉ twice) {A : Mat 2} (hd : A.det ≠ 0) :
    ∃ T : Mat 2, T.det ≠ 0 ∧ T * frame (σ x) (σ x) = σ.toRingHom.mapMatrix A := by
  let B := frame (σ x) (σ x)
  have hb : B.det ≠ 0 := det_frame (off σ h)
  refine ⟨σ.toRingHom.mapMatrix A * B⁻¹,?_,?_⟩
  · rw [Matrix.det_mul,← RingHom.map_det,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero ((map_ne_zero σ).mpr hd) (inv_ne_zero hb)
  exact Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hb)

theorem conjugate_state (C : MatchCurve) :
    ∃ D : MatchCurve, D.x = σ C.x ∧ D.y 0 = σ (C.y 0) ∧ ConjugateODE σ C.state D.state := by
  obtain ⟨T,hT,ha⟩ := exists_marking σ C.hx C.det_A
  obtain ⟨U,hU,hb⟩ := exists_marking σ C.hy C.det_B
  have he : wedge (T * frame (σ C.x) (σ C.x)) (U * frame (σ (C.y 0)) (σ (C.y 0))) = 0 := by
    rw [ha,hb]
    change σ (C.A 0 0 0)*σ (C.B 0 1 0)-σ (C.A 0 1 0)*σ (C.B 0 0 0) = 0
    rw [← map_mul,← map_mul,← map_sub,map_eq_zero]
    exact C.eqn.self_of_nhds
  obtain ⟨Y,hY,h₀,h⟩ := implicit_matching (off σ C.hx) (off σ C.hy) T U hT hU he
  let D : MatchCurve := ⟨σ C.x,Y,off σ C.hx,h₀.symm ▸ off σ C.hy,hY,T,U,hT,hU,h⟩
  have hA : D.A 0 = σ.toRingHom.mapMatrix (C.A 0) := by
    change T * frame (σ C.x+0) (σ C.x+0) = _
    simpa only [add_zero] using ha
  have hB : D.B 0 = σ.toRingHom.mapMatrix (C.B 0) := by
    change U * frame (Y 0) (Y 0) = _
    rw [h₀,hb]
  refine ⟨D,rfl,h₀,ode ?_⟩
  rintro (i|i|i)
  · fin_cases i
    · change σ (C.x+0) = σ C.x+0
      simp only [add_zero]
    · exact h₀.symm
  · exact congrArg (fun T : Mat 2 => T i.1 i.2) hA.symm
  · exact congrArg (fun T : Mat 2 => T i.1 i.2) hB.symm

end PlaneGraph.MatchCurve
end
end ZilberPink.Legendre
