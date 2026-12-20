import ZilberPink.HiggsScalarEndGauge
import ZilberPink.HiggsScalarApproximation
import ZilberPink.PlaneVariationAdapted

/-!
# A rational upper frame for the unipotent ramified extension
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation HodgeMinors AffineLine DiskFlow FilteredLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
    (F : Global V (line_curve P)) (q : Pole P) (c : ℂ)

local notation "E" => V.endBasis (line_curve P) q
local notation "D" => Variation.LogPuncture.D (Variation.EndBasis.G E)
local notation "s" => param q (Residue.Data.m D)

theorem det_near {B : ℂ → Mat r} (hb : AnalyticAt ℂ B 0) (hd : (B 0).det ≠ 0) :
    ∀ᶠ t in l, (B t).det ≠ 0 := by
  have hk : AnalyticAt ℂ (fun t => (B t).det) 0 := by
    simp_rw [Matrix.det_apply']
    exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun _ _ => LogDegree.analytic_entry hb _ _)
  exact (hk.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds

theorem analytic_end_upper (ha : F.Adapted) (hc : q.scale * c^(D).m = 1) (hn : c ≠ 0) :
    ∃ K : ℂ → Mat r, AnalyticAt ℂ K 0 ∧ (K 0).det ≠ 0 ∧
      ∀ᶠ t in l, upper V.label ((K t)⁻¹ * endGauge F q c t) := by
  obtain ⟨G,hG,h₀,h⟩ := (E).G.bounds.ramified.extension
  let K := fun t : ℂ => G (c*t)
  refine ⟨K,(frobenius_analytic hG).comp_of_eq (analyticAt_const.fun_mul analyticAt_id) (mul_zero c),
    by simpa [K] using h₀,?_⟩
  filter_upwards [(scale_tends hn).eventually (h.and eventually_disk),param_near q (D).pos,endGauge_between F q c hn]
    with t ht hp hd
  obtain ⟨γ,hγ,hb⟩ := (E).marker_path ht.2.1 ht.2.2.le
  let Z := endGauge F q c t
  let R := phase (D).N (-logCoord (c*t))
  let y := line P (s t)
  let B := ((E).marker (c*t)).l
  have hr : R * Z = B * F.F (s t) := by
    rw [show R = B * (E).ramified (c*t) from ((E).marker_ramified ht.2.1 ht.2.2.le).symm,
      show Z = _ from endGauge_eq F q c hc t,mul_assoc,mul_nonsing_inv_cancel_left _ _
        (isUnit_iff_ne_zero.mpr ((E).ramified_det ht.2.1))]
  have hstep (A C : Mat r) (p) : step V.label (A*C) p = A.mulVec '' step V.label C p := columnSpace_mul ..
  have he : (V.transportedFrame γ).val = B * V.H y y := by
    change (V.transportChange γ).l * V.H (line P ((E).place (c*t))) (line P ((E).place (c*t))) = _
    rw [hγ,place_eq q c hc]
  have hL (p) : step V.label (R*K t) p = step V.label (R*Z) p := by
    have hh : step V.label (R*K t) p = step V.label (diskFrame (E).half (E).G.k (D).m (c*t)) p := ht.1.2 p
    rw [hh,← hb,he,hr,← mul_one (F.F (s t)),hstep B _,hstep B _,hstep (F.F (s t)),← ha _ hp.2 p,← hstep (F.F (s t)),
      Global.H,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (F.basis _))]
  apply (PlaneFlag.upper_iff V.label ht.1.1 hd.1).mpr
  intro p
  have he' := congrArg (Set.image R⁻¹.mulVec) (hL p)
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr (phase_det _ _)
  simpa only [← hstep,nonsing_inv_mul_cancel_left _ _ hu] using he'

theorem rational_end_upper (ha : F.Adapted) (hc : q.scale * c^(D).m = 1) (hn : c ≠ 0) :
    ∃ U K : ℂ → Mat r, RationalMatrix U ∧ (∀ t, upper V.label (U t)) ∧
      AnalyticAt ℂ K 0 ∧ (K 0).det ≠ 0 ∧ ∀ᶠ t in l, endGauge F q c t = K t * U t := by
  obtain ⟨B,hB,hb,he⟩ := analytic_end_upper F q c ha hc hn
  have hd : ∀ᶠ t in l, ((B t)⁻¹ * endGauge F q c t).det ≠ 0 := by
    filter_upwards [det_near hB hb,endGauge_between F q c hn] with t ht hk
    rw [det_mul]
    exact mul_ne_zero ((B t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr ht)).ne_zero hk.1
  have hm := meromorphic_product (LogDegree.analytic_inverse hB hb).meromorphicAt (mero_endGauge F q c)
  obtain ⟨U,J,hU,hu,hJ,hj,hh⟩ := approximate_upper hm (mero_inverse hm) he hd
  have hn' : (J 0).det ≠ 0 := by simp [hj]
  refine ⟨U,fun t => B t * (J t)⁻¹,hU,hu,hB.fun_mul (LogDegree.analytic_inverse hJ hn'),by simpa [hj] using hb,?_⟩
  filter_upwards [hh,det_near hB hb,det_near hJ hn'] with t ht hb hj
  rw [ht,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hj),
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hb)]

end
end ZilberPink.ArithmeticDerivation
