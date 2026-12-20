import ZilberPink.PlaneFlagMeromorphic
import ZilberPink.PlaneFlagCorrect

/-!
# A polynomial frame adapted to a flag on the punctured line

Assume analytic representatives through every finite point
and a meromorphic representative at infinity. The resulting
polynomial matrix is invertible on the entire affine line.
-/

namespace ZilberPink.Coordinates.PlaneFlag

open Set Filter PlaneBundle
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {P : Finset ℂ} {H : ℂ → Mat r}

theorem analytic_evaluate (B : PolMat r) (z : ℂ) : AnalyticAt ℂ (evaluate B) z :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => analyticAt_id.aeval_polynomial (B i j)

theorem LocalFrames.exists_adapted (h : LocalFrames a P H) :
    ∃ D : PolMat r, Adapted a H D ∧ D.det ≠ 0 := by
  obtain ⟨B,z,hz⟩ := h.normal_center
  obtain ⟨D,hD⟩ := rational_numerator (h.mero B) (h.mero_infinity B)
  refine ⟨D,?_,?_⟩
  · filter_upwards [hD,P.eventually_cofinite_notMem] with t ht hp
    obtain ⟨c,_,hc⟩ := ht
    intro i j hij
    rw [hc,Matrix.mul_smul,Matrix.smul_apply,normal_upper a (h.basis t hp) B i j hij,smul_zero]
  obtain ⟨t,ht,c,hc,he⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and
    (hD.filter_mono (nhdsNE_le_cofinite z))).exists
  intro h'
  have hh : (evaluate D t).det = 0 := by rw [evaluate_det,h',Polynomial.eval_zero]
  rw [he,Matrix.det_smul] at hh
  exact mul_ne_zero (pow_ne_zero _ hc) ht hh

theorem LocalFrames.steps (h : LocalFrames a P H) {D : PolMat r} (hD : Adapted a H D)
    (hu : ∀ t, (evaluate D t).det ≠ 0) {z : ℂ} (hz : z ∉ P) :
    ∀ p, step a (evaluate D z) p = step a (H z) p := by
  obtain ⟨F,hf,hn,he⟩ := h.localFrame z
  have ha := analyticAt_flagMatch a (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i))
    (fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analytic_evaluate D z) i))
  have hb : ∀ᶠ t in 𝓝[≠] z, flagMatch a (F t) (evaluate D t) = 0 := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,Fuchsian.eventually_off P z,
      ((analytic_det hf).continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
      hD.filter_mono (nhdsNE_le_cofinite z)] with t ht ho hd hd'
    exact (flagMatch_eq_zero a hd (hu t)).mpr fun p =>
      (ht ho p).trans ((upper_iff a (h.basis t ho) (hu t)).mp hd' p)
  have hh := (ha.frequently_zero_iff_eventually_zero.mp hb.frequently).self_of_nhds
  exact fun p => ((flagMatch_eq_zero a hn (hu z)).mp hh p).symm.trans (he.self_of_nhds hz p)

theorem LocalFrames.exists_frame (h : LocalFrames a P H) :
    ∃ D : PolMat r, (∀ z, (evaluate D z).det ≠ 0) ∧
      ∀ z ∉ P, ∀ p, step a (evaluate D z) p = step a (H z) p := by
  obtain ⟨B,hB,hn⟩ := h.exists_adapted
  obtain ⟨D,hD,hd⟩ := hB.correct hn
  exact ⟨D,hd,fun _ hz => h.steps hD hd hz⟩

end
end ZilberPink.Coordinates.PlaneFlag
