import ZilberPink.DirichletWeightedDifferential

/-!
# The weighted parameter drift and the defect of the square estimate
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
  {x : E} {H : E → Mat r} {μ : E → ℂ} {u v : E × E}

def residual (c : ℂ) (H : E → Mat r) (u : E × E) (x : E) :=
  tau H u x + star c • speed H u x + c • speed H (bar u) x

def pairing (c : ℂ) (H : E → Mat r) (u v : E × E) (x : E) :=
  trPair (tau H v x) (residual c H u x)

theorem pairing_re (h : MetricGerm H x) (u v : E × E) (c : ℂ) :
    (pairing c H u v x).re = (trPair (tau H v x) (tau H u x)).re +
      2 * (star c * trPair (tau H v x) (speed H u x)).re := by
  have he := (dual_tau h v).pair (dual_speed h u) h.unit
  rw [trPair_comm (speed H (bar u) x)] at he
  rw [pairing,residual,trPair_add,trPair_add,trPair_smul,trPair_smul,he]
  have ht : c * star (trPair (tau H v x) (speed H u x)) = star (star c * trPair (tau H v x) (speed H u x)) := by
    simp [mul_comm]
  rw [ht,Complex.add_re,Complex.add_re]
  simp only [Complex.star_def,Complex.conj_re]
  ring

theorem estimate (h : MetricGerm H x) (k : Centered μ x u) (c : ℂ) :
    0 ≤ (mixed u (density H μ v) x - 2 * W (bar v) (fluxC H u v) x -
      W v (W (bar u) (fluxA H u v)) x + W (bar v) (W (bar u) (fluxB H u v)) x).re +
      4 * (star c * (W u (density H μ v) x - W v (fluxA H u v) x)).re +
      2 * ‖c‖^2 * (density H μ v x).re + 2 * (pairing c H u v x).re := by
  have hd := (dual_speed h v).square_estimate (dual_shear (μ := μ) (u := u) (v := v) h)
    h.positive.self_of_nhds (-c)
  rw [star_neg,neg_mul,Complex.neg_re,norm_neg] at hd
  have hr := ric_nonneg (u := u) (v := v) h
  have he : mixed u (density H μ v) x - 2 * W (bar v) (fluxC H u v) x -
      W v (W (bar u) (fluxA H u v)) x + W (bar v) (W (bar u) (fluxB H u v)) x =
      2 * trPair (shearBar H μ u v x) (shear H μ u v x) + ric H u v x / 2 -
        2 * trPair (tau H v x) (tau H u x) := by
    rw [second h k]
    ring
  have hf : W u (density H μ v) x - W v (fluxA H u v) x =
      trPair (speed H v x) (shear H μ u v x) - trPair (tau H v x) (speed H u x) := by
    rw [first h k]
    ring
  rw [he,hf,pairing_re h,density,k.deformed_eq,area,current,mul_sub]
  simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.mul_re (2:ℂ)]
  norm_num at hd ⊢
  linarith only [hd,hr]

end
end ZilberPink.Energy.Dirichlet.Weighted
