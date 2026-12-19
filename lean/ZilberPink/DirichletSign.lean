import ZilberPink.DirichletDensity

/-!
# Completing the square in the metric trace pairing
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder

noncomputable section

variable {r : ℕ}

theorem Dual.square_estimate {H A B C D : Mat r} (h : Dual H A B) (k : Dual H C D)
    (hh : H.PosDef) (c : ℂ) :
    2 * (star c * trPair A C).re ≤ (trPair D C).re + ‖c‖^2 * (trPair A B).re := by
  have hu := (isUnit_iff_isUnit_det _).mp hh.isUnit
  have hd := ((k.symm hh.isHermitian).sub (h.scale (star c))).pos hh
  rw [star_star,trPair_diff,h.pair k hu] at hd
  have he : c * star (trPair A C) = star (star c * trPair A C) := by simp [mul_comm]
  have hx : star c * c = (‖c‖^2 : ℝ) := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  rw [he,hx] at hd
  simp only [Complex.add_re,Complex.sub_re,Complex.star_def,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hd ⊢
  linarith only [hd]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {H : E → Mat r} {μ : E → ℂ} {u v : E × E}

theorem density_real (h : MetricGerm H x) : star (density H μ v x) = density H μ v x := by
  have hv := dual_speed h v
  have hw := hv.symm h.positive.self_of_nhds.isHermitian
  have ha := (hv.pair hw h.unit).symm
  have hb := (hv.pair hv h.unit).symm
  have hc := (hw.pair hw h.unit).symm
  simp only [density,deformed,Pi.inv_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.star_apply,
    Pi.one_apply,area,hopf,current,star_mul,star_sub,star_add,star_inv₀,star_one,star_star,ha,hb,hc]
  ring

theorem density_estimate (h : MetricGerm H x) (k : Centered μ x u)
    (hz : cov H (bar v) (speed H v) x = 0) (c : ℂ) :
    4 * (star c * (W u (density H μ v) x - W v (fluxA H u v) x)).re ≤
      (mixed u (density H μ v) x - 2 * W (bar v) (fluxC H u v) x -
        W v (W (bar u) (fluxA H u v)) x + W (bar v) (W (bar u) (fluxB H u v)) x).re +
        2 * ‖c‖^2 * (density H μ v x).re := by
  have hd := (dual_speed h v).square_estimate (dual_shear (μ := μ) (u := u) (v := v) h)
    h.positive.self_of_nhds c
  have hr := ric_nonneg (u := u) (v := v) h
  have he : mixed u (density H μ v) x - 2 * W (bar v) (fluxC H u v) x -
        W v (W (bar u) (fluxA H u v)) x + W (bar v) (W (bar u) (fluxB H u v)) x =
      2 * trPair (shearBar H μ u v x) (shear H μ u v x) + ric H u v x / 2 := by
    rw [mixed_density h k hz]
    ring
  rw [he,W_density_shear h k hz,add_sub_cancel_left,density,k.deformed_eq,area,current]
  rw [Complex.add_re,Complex.div_ofNat_re,Complex.mul_re (2:ℂ)]
  norm_num at hd ⊢
  linarith only [hd,hr]

end
end ZilberPink.Energy.Dirichlet
