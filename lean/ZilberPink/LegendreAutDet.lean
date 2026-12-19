import ZilberPink.UpperChartsBetti

/-!
# The weighted elliptic Wronskian in every marking
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

namespace Patch

private theorem det_middle {z : ℂ} (h : z ∈ cut) :
    z*(1-z)*(legendreFrame middle.sol z).det = Complex.I * W (1/2) := by
  rw [det_legendreFrame (middle.analytic_solution h) (analytic_tau h) (.of_forall fun _ => rfl),
    (tau_deriv h).deriv,W_eq h cut_half]
  change z*(1-z)*(-(-Complex.I * W (1/2) / den z) * (1*K z)^2) = _
  unfold den
  field_simp [cut_ne_zero h,sub_ne_zero.mpr (cut_ne_one h).symm,K_ne h.1]

theorem det_eq {z : ℂ} {i j : Patch} (hi : z ∈ i.region) (hj : z ∈ j.region) :
    (legendreFrame i.sol z).det = (legendreFrame j.sol z).det := by
  let T := transition i j z
  let V := (Int.castRingHom ℂ).mapMatrix (T : ZMat)
  have he : legendreFrame i.sol z = V * legendreFrame j.sol z :=
    legendreFrame_change V (j.analytic_solution hj) ((near_sol_transition hi hj).mono fun _ h => h.symm)
  have hd : V.det = 1 := by
    unfold V
    rw [← RingHom.map_det,show (T : ZMat).det = 1 from T.2,map_one]
  rw [he,Matrix.det_mul,hd,one_mul]

theorem weighted_det {z : ℂ} (i : Patch) (h : z ∈ i.region) :
    z*(1-z)*(legendreFrame i.sol z).det = Complex.I * W (1/2) := by
  have hh (w : ℂ) (hw : w.im ≠ 0) : w*(1-w)*(legendreFrame i.sol w).det = Complex.I * W (1/2) := by
    rw [det_eq (nonreal hw i) (nonreal hw middle)]
    exact det_middle (cut_nonreal hw)
  by_contra hn
  have hz : z.im = 0 := by by_contra he; exact hn (hh z he)
  have ha : AnalyticAt ℂ (fun w => w*(1-w)*(legendreFrame i.sol w).det) z :=
    (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul (by
      simp only [Matrix.det_fin_two]
      have hd := analytic_legendreFrame (i.analytic_solution h)
      exact ((hd 0 0).mul (hd 1 1)).sub ((hd 0 1).mul (hd 1 0)))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (ha.continuousAt.eventually_ne hn)
  let w : ℂ := z + (↑(ε/2) : ℂ)*Complex.I
  have hm : w ∈ Metric.ball z ε := by
    unfold w
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact he hm (hh w (by simp [w,Complex.mul_im,hz,hε.ne']))

end Patch
end
end ZilberPink.Legendre
