import ZilberPink.DirichletWeightedVariation
import ZilberPink.DirichletWeightedScalar

/-!
# Lower bound on the weighted energy Laplacian
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Trials

open Filter Set MeasureTheory Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {K : Set ℂ} {t : ℂ} (P : Trials r K t) {h : ℂ → ℝ}

theorem lap_bound (hh : Smooth h t) (hp : 0 < h t) :
    2 * h t * P.energy t * Weak.lap h t - 2 * h t ^ 2 * (total K (P.error (drift h t)) t).re ≤
      Weak.lap (weight h P.energy) t := by
  rw [lap_weight hh P.energy_smooth hp.ne']
  linarith only [mul_nonneg (sq_nonneg (h t)) (P.integrated (drift h t))]

theorem error_eq_zero {c : ℂ} (he : ∀ z ∈ interior K, tau (P.H z) Z (t,z) = 0 ∨
    residual c (P.H z) T (t,z) = 0) : total K (P.error c) t = 0 := by
  have hn : ∀ᵐ z : ℂ ∂volume, z ∉ frontier K := by simpa only [ae_iff,not_not,setOf_mem_eq] using P.null
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem P.compact.isClosed.measurableSet,ae_restrict_of_ae hn] with z hz hz'
  have hi : z ∈ interior K := by
    by_contra ht
    exact hz' ⟨subset_closure hz,ht⟩
  rcases he z hi with hx | hx
  · simp only [error,pairing,hx,zero_trPair,Pi.zero_apply]
  simp only [error,pairing,hx,trPair_zero,Pi.zero_apply]

theorem lap_nonneg (hh : Smooth h t) (hp : 0 < h t) (hL : Weak.lap h t = 0)
    (he : ∀ z ∈ interior K, tau (P.H z) Z (t,z) = 0 ∨ residual (drift h t) (P.H z) T (t,z) = 0) :
    0 ≤ Weak.lap (weight h P.energy) t := by
  simpa only [hL,P.error_eq_zero he,Complex.zero_re,mul_zero,sub_zero] using P.lap_bound hh hp

theorem drift_bound (c : ℂ) :
    -(2 * (total K (P.error c) t).re) ≤ Weak.lap P.energy t +
      4 * (c.re * D 1 P.energy t - c.im * D Complex.I P.energy t) + 2 * ‖c‖^2 * P.energy t := by
  have he := P.integrated c
  rw [W_cx P.energy_smooth,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im] at he
  change 0 ≤ Weak.lap P.energy t + 4 * (c.re * D 1 P.energy t - (-c.im) * (-D Complex.I P.energy t)) +
    2 * ‖c‖^2 * P.energy t + 2 * (total K (P.error c) t).re at he
  linarith only [he]

end
end ZilberPink.Energy.Dirichlet.Weighted.Trials
