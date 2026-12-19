import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal distance on a straight segment

For a unit speed segment staying at distance ε from every
puncture, the integral grows logarithmically in length divided
by ε. Use a closest approach for each individual puncture.
-/

namespace ZilberPink.Energy

open MeasureTheory Metric Filter Set

noncomputable section

variable {s t u ε : ℝ}

private theorem continuous_reciprocal (he : 0 < ε) (u : ℝ) :
    Continuous (fun x : ℝ => (ε + |x - u|)⁻¹) :=
  (continuous_const.add (continuous_id.sub continuous_const).abs).inv₀
    (fun x => (add_pos_of_pos_of_nonneg he (abs_nonneg (x-u))).ne')

private theorem integral_reciprocal (he : 0 < ε) (hu : u ∈ Icc s t) :
    (∫ x in s..t, (ε + |x-u|)⁻¹) ≤ 2 * Real.log ((ε + (t-s))/ε) := by
  have hl : (∫ x in s..u, (ε + |x-u|)⁻¹) = Real.log ((ε + u - s)/ε) := calc
    _ = ∫ x in s..u, ((ε+u) - x)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu.1]
      intro x hx
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    _ = ∫ x in ε+u-u..ε+u-s, x⁻¹ := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) _
    _ = _ := by rw [add_sub_cancel_right,integral_inv_of_pos he (by linarith [hu.1])]
  have hr : (∫ x in u..t, (ε + |x-u|)⁻¹) = Real.log ((ε - u + t)/ε) := calc
    _ = ∫ x in u..t, ((ε-u) + x)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu.2]
      intro x hx
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      ring
    _ = ∫ x in ε-u+u..ε-u+t, x⁻¹ := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) _
    _ = _ := by rw [sub_add_cancel,integral_inv_of_pos he (by linarith [hu.2])]
  have hi (a b : ℝ) : IntervalIntegrable (fun x => (ε + |x-u|)⁻¹) volume a b :=
    (continuous_reciprocal he u).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi s u) (hi u t),hl,hr,two_mul]
  apply add_le_add
  · exact Real.log_le_log (div_pos (by linarith [hu.1]) he) (div_le_div_of_nonneg_right (by linarith [hu.2]) he.le)
  · exact Real.log_le_log (div_pos (by linarith [hu.2]) he) (div_le_div_of_nonneg_right (by linarith [hu.1]) he.le)

variable {γ : ℝ → ℂ}

private theorem continuousOn_dist (hc : ContinuousOn γ (Icc s t)) (z : ℂ) :
    ContinuousOn (fun x => dist (γ x) z) (Icc s t) := by
  simp only [dist_eq_norm]
  exact (hc.sub continuousOn_const).norm

private theorem continuousOn_inv_dist (hc : ContinuousOn γ (Icc s t)) {z : ℂ}
    (he : 0 < ε) (h : ∀ x ∈ Icc s t, ε ≤ dist (γ x) z) :
    ContinuousOn (fun x => (dist (γ x) z)⁻¹) (Icc s t) :=
  (continuousOn_dist hc z).inv₀ fun x hx => (he.trans_le (h x hx)).ne'

theorem inv_dist_integral_le (hst : s ≤ t) (hc : ContinuousOn γ (Icc s t))
    (hd : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, |u-v| ≤ dist (γ u) (γ v))
    {z : ℂ} (he : 0 < ε) (h : ∀ x ∈ Icc s t, ε ≤ dist (γ x) z) :
    (∫ x in s..t, (dist (γ x) z)⁻¹) ≤ 6 * Real.log ((ε + (t-s))/ε) := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (show ContinuousOn (fun x => dist (γ x) z) (Icc s t) from continuousOn_dist hc z)
  calc
    _ ≤ ∫ x in s..t, 3 * (ε + |x-u|)⁻¹ := by
      refine intervalIntegral.integral_mono_on hst ((continuousOn_inv_dist hc he h).intervalIntegrable_of_Icc hst)
        (((continuous_reciprocal he u).intervalIntegrable _ _).const_mul _) ?_
      intro x hx
      rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (he.trans_le (h x hx)) (by positivity)]
      have hh : dist (γ u) z ≤ dist (γ x) z := hm hx
      linarith [h x hx,hd x hx u hu,dist_triangle_right (γ x) (γ u) z]
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      linarith [integral_reciprocal he hu]

theorem inv_infDist_integral_le (hst : s ≤ t) (hc : ContinuousOn γ (Icc s t))
    (hd : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, |u-v| ≤ dist (γ u) (γ v))
    {F : Finset ℂ} (hn : F.Nonempty) (he : 0 < ε) (h : ∀ x ∈ Icc s t, ε ≤ infDist (γ x) F) :
    (∫ x in s..t, (infDist (γ x) F)⁻¹) ≤ 6 * F.card * Real.log ((ε + (t-s))/ε) := by
  have hz (z : ℂ) (hz' : z ∈ F) (x : ℝ) (hx : x ∈ Icc s t) : ε ≤ dist (γ x) z :=
    (h x hx).trans (infDist_le_dist_of_mem hz')
  have ha : ContinuousOn (fun x => (infDist (γ x) F)⁻¹) (Icc s t) :=
    ((lipschitz_infDist_pt (↑F : Set ℂ)).continuous.comp_continuousOn hc).inv₀
      fun x hx => (he.trans_le (h x hx)).ne'
  have hb (z : ℂ) (hz' : z ∈ F) := continuousOn_inv_dist hc he (hz z hz')
  calc
    _ ≤ ∫ x in s..t, ∑ z ∈ F, (dist (γ x) z)⁻¹ := by
      refine intervalIntegral.integral_mono_on hst (ha.intervalIntegrable_of_Icc hst)
        ((continuousOn_finsetSum F hb).intervalIntegrable_of_Icc hst) ?_
      intro x _
      obtain ⟨z,hz',hval⟩ := F.finite_toSet.isCompact.exists_infDist_eq_dist hn (γ x)
      rw [hval]
      exact Finset.single_le_sum (f := fun z => (dist (γ x) z)⁻¹) (fun _ _ => inv_nonneg.mpr dist_nonneg) hz'
    _ = ∑ z ∈ F, ∫ x in s..t, (dist (γ x) z)⁻¹ :=
      intervalIntegral.integral_finsetSum fun z h' => (hb z h').intervalIntegrable_of_Icc hst
    _ ≤ ∑ _z ∈ F, 6 * Real.log ((ε + (t-s))/ε) :=
      Finset.sum_le_sum fun z h' => inv_dist_integral_le hst hc hd he (hz z h')
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

end
end ZilberPink.Energy
