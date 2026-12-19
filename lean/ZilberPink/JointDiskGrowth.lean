import ZilberPink.JointDiskLift
import ZilberPink.JointDiskDiagonal
import ZilberPink.CollisionGrowth

/-! # The growth condition at one logarithmic divisor -/

namespace ZilberPink.Coordinates.WeightEstimate.Pencils

open HodgeMinors Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r} {N : Mat r}

private theorem small (C : ℝ) (d m : ℕ) :
    ContinuousAt (fun t : ℂ => (C * ‖logCoord t‖^d)^m * ‖t‖) 0 := by
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  rw [continuousAt_iff_punctured_nhds]
  simp only [norm_zero,mul_zero]
  have hu := (hL.small (d*m)).norm.const_mul (C^m)
  simp only [id_eq,norm_mul,norm_pow,norm_zero,mul_zero] at hu
  refine hu.congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pow_mul,mul_pow]
  ring

theorem endData (h : Pencils w a Q H N) (hj : Joint a H) :
    Relative.EndData w a Q (disk H) (twist N) Prod.fst (1,0) 1 := by
  have hL : LogPolynomial.Growth (𝓝[≠] (0:ℂ)) id logCoord :=
    logCoord_growth (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  refine ⟨analyticAt_fst,by simp,h.ordinary hj,h.branch,?_,?_⟩
  · obtain ⟨C,n,hC,hb⟩ := h.diagonal
    have hf : LogPolynomial.Frame (fun _ z => phase N z * (formMatrix Q)⁻¹) :=
      (LogPolynomial.Frame.exp_nilpotent h.nilp).mul (LogPolynomial.Frame.analytic (fun _ _ => analyticAt_const))
    obtain ⟨D,l,hd⟩ := hf.polynomial_bound
    let A := max C (D:ℝ)
    let d := max n l
    have hp : 0 ≤ A := hC.trans (le_max_left ..)
    refine ⟨fun x => A * ‖logCoord x.1‖^d,?_,fun m => Eventually.of_forall fun x hx => ?_⟩
    · have hz := eventually_nhdsWithin_iff.mp (logCoord_im.eventually (eventually_ge_atTop 1))
      filter_upwards [continuousAt_fst.eventually hz,continuousAt_snd.eventually hb] with x hx hy hn
      have hi := hx hn
      have ha : 1 ≤ ‖logCoord x.1‖ := hi.trans (Complex.im_le_norm _)
      refine ⟨by positivity,fun i => (hy _ hi i).trans (mul_le_mul (le_max_left ..)
        (pow_le_pow_right₀ ha (le_max_left ..)) (by positivity) hp),fun i j => ?_⟩
      have he := hd.self_of_nhds (-logCoord x.1) (by rwa [norm_neg]) i j
      rw [norm_neg] at he
      exact he.trans (mul_le_mul (le_max_right ..) (pow_le_pow_right₀ ha (le_max_right ..)) (by positivity) hp)
    exact (small A d m).comp_of_eq continuousAt_fst hx
  obtain ⟨C,n,hC⟩ := (LogPolynomial.Frame.exp_nilpotent h.nilp).polynomial_bound
  refine ⟨logCoord,C,n,hL,?_⟩
  filter_upwards [hL.large.eventually (eventually_ge_atTop 1)] with t ht i j
  have hi : (phase N (-logCoord t))⁻¹ = phase N (logCoord t) :=
    Matrix.inv_eq_right_inv (phase_neg_mul _ _)
  simp only [twist,Prod.smul_fst,smul_eq_mul,mul_one,hi]
  exact hC.self_of_nhds (logCoord t) ht i j

end ZilberPink.Coordinates.WeightEstimate.Pencils
