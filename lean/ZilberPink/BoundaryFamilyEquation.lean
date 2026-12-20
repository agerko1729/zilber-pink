import ZilberPink.BoundaryFamilyPuncture
import ZilberPink.BoundaryFamilyPull
import ZilberPink.BoundaryPositivityResidue

/-! The central comparison satisfies the connection equation with
the normalized residue obtained from the actual peripheral monodromy. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation HodgeMinors LogDegree DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r}
  {A : ℂ → Mat r} {p : Pole P} (J : V.EndBasis (line P) p) (R : Realization V A)

def logResidue := turn⁻¹ • J.G.D.L

def logPole (B : Mat r) (t : ℂ) := t⁻¹ • B

theorem normal_logPole {B : Mat r} (hb : UnitSpectrum B) : NormalAt (logPole B) 0 := by
  refine ⟨fun _ => B,analyticAt_const,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [logPole,sub_zero,smul_inv_smul₀ (show t ≠ 0 from ht)]

theorem logResidue_spectrum : UnitSpectrum (logResidue J) :=
  unitSpectrum_of_normalized J.G.D.normalized

theorem logGauge_det {q : ℂ} (hn : q ≠ 0) (hq : ‖q‖ ≤ 1) : (logGauge J R q).det ≠ 0 := by
  have h := R.det (line P (axis p q))
  rw [coord_line (axis_mem p hn hq)] at h
  rw [logGauge,det_mul]
  exact mul_ne_zero (J.G.toLog_det q) (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr h)).ne_zero

theorem logGauge_equation {q : ℂ} (hn : q ≠ 0) (hq : ‖q‖ < 1) :
    Between (pull (axis p) A) (logPole (logResidue J)) (logGauge J R) q := by
  let f := line P ∘ axis p
  let x := f q
  let B := V.localBasis f J.G.diskBasis q
  let C := R.C x ∘ axis p
  have hz := axis_mem p hn hq.le
  have hx : AffineLine.coord x = axis p q := coord_line hz
  have ha : AnalyticAt ℂ (axis p) q := (p.analytic_back (mul_ne_zero p.scale_ne hn)).comp_of_eq
    (analyticAt_const.fun_mul analyticAt_id) rfl
  have hd : (C q).det ≠ 0 := by simpa only [C,Function.comp_apply,←hx] using R.det x
  have hc : HasDerivAt C (pull (axis p) A q * C q) q := by
    have he := R.equation x
    rw [hx] at he
    exact (he.scomp q ha.differentiableAt.hasDerivAt).congr_deriv (smul_mul_assoc ..).symm
  have hb : B q = J.G.diskBasis q := V.localBasis_self ..
  have hB : HasDerivAt B (-(q⁻¹*turn⁻¹) • (B q * J.G.D.L)) q := by
    rw [hb]
    have hu := (J.G.local_connection (g:=f) (b:=id) analyticAt_id hn hq
      (Eventually.of_forall fun t => congrArg (line P) (axis_disk p t).symm)).2
    simpa only [id_eq,(hasDerivAt_id q).deriv,one_div,_root_.mul_inv_rev,Function.comp_id] using hu
  have hi : HasDerivAt (fun t => (B t)⁻¹) (logPole (logResidue J) q * (B q)⁻¹) q := by
    have hu : (B q).det ≠ 0 := hb.symm ▸ J.G.diskBasis_det q
    apply (inverse_derivative hB hu).congr_deriv
    rw [neg_smul,neg_mul_neg,mul_smul_comm,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu),
      logPole,logResidue,smul_smul]
  apply horizontal_of_frames 1 hc hi hd
  have hh := (line_curve P).near hz ((V.openPatch x x (V.covers _)).and (R.overlap x))
  filter_upwards [ha.continuousAt.eventually hh,ha.continuousAt.eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)]
    with t ht hzt
  let y := line P (axis p t)
  let e := V.transition (V.covers y) ht.1
  have he : R.C y (axis p t) * e.l = C t := by simpa only [coord_line hzt] using ht.2 ht.1
  have he' : B t = e.v * J.G.diskBasis t := rfl
  rw [he',←he,Matrix.mul_inv_rev,Matrix.mul_inv_rev,J.G.inv_diskBasis,inv_eq_right_inv e.vl,
    inv_eq_right_inv e.lv,mul_one,mul_assoc,←mul_assoc e.l,e.lv,one_mul]
  rfl

theorem logGauge_analytic {q : ℂ} (hn : q ≠ 0) (hq : ‖q‖ < 1) : AnalyticAt ℂ (logGauge J R) q := by
  have he : ∀ᶠ z in 𝓝 q, DifferentiableAt ℂ (logGauge J R) z := by
    filter_upwards [eventually_ne_nhds hn,continuous_norm.continuousAt.eventually (gt_mem_nhds hq)] with z hn hz
    exact (logGauge_equation J R hn hz).differentiableAt
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp he
  exact (show DifferentiableOn ℂ (logGauge J R) (Metric.ball q a) from
    fun _ ht => (h ht).differentiableWithinAt).analyticAt (Metric.ball_mem_nhds _ ha)

end
end ZilberPink.Fuchsian.BoundaryFamily
