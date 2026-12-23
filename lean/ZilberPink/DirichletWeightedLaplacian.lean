import ZilberPink.DirichletWeightedData
import ZilberPink.DirichletWeightedScalar

/-!
# Lower bound on the weighted energy Laplacian
-/

/-!
## The integrated residual in the energy inequality
-/

namespace ZilberPink.Energy.Dirichlet.Weighted.Trials

open Filter Set MeasureTheory Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {K : Set ℂ} {t z : ℂ} (P : Trials r K t)

def first := W T P.value - W Z P.A

def second := mixed T P.value - (2:ℂ) • W (bar Z) P.C - W Z (W (bar T) P.A) + W (bar Z) (W (bar T) P.B)

theorem first_smooth : Along K P.first t := (P.value_smooth.W T).sub (P.A_smooth.W Z)

theorem second_smooth : Along K P.second t :=
  ((((P.value_smooth.W T).W (bar T)).sub ((P.C_smooth.W _).scale _)).sub
    ((P.A_smooth.W _).W _)).add ((P.B_smooth.W _).W _)

theorem complex_energy : cx P.energy =ᶠ[𝓝 t] total K P.value := by
  filter_upwards [P.real_near,P.value_smooth.near P.compact] with s hs hd
  apply Complex.conj_eq_iff_re.mp
  change Complex.conjCLE.toContinuousLinearMap (∫ z in K, P.value (s,z)) = ∫ z in K, P.value (s,z)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hd.integrable P.compact)]
  exact setIntegral_congr_fun P.compact.isClosed.measurableSet hs

theorem W_energy : W hol (cx P.energy) t = total K P.first t := by
  rw [W_congr _ P.complex_energy,W_total P.compact P.value_smooth,first,
    total_sub P.compact (P.value_smooth.W T) (P.A_smooth.W Z),P.A_zero,sub_zero]
  rfl

theorem mixed_energy : mixed hol (cx P.energy) t = total K P.second t := by
  have h : Along K (mixed T P.value) t := (P.value_smooth.W T).W (bar T)
  have hc := (P.C_smooth.W (bar Z)).scale 2
  have ha := (P.A_smooth.W (bar T)).W Z
  have hb := (P.B_smooth.W (bar T)).W (bar Z)
  rw [mixed_congr P.complex_energy,mixed_total P.compact P.value_smooth,second,
    total_add P.compact ((h.sub hc).sub ha) hb,total_sub P.compact (h.sub hc) ha,total_sub P.compact h hc,
    total_scale,P.C_zero,P.WA_zero,P.WB_zero,mul_zero,sub_zero,sub_zero,add_zero]
  rfl

theorem estimate (hz : z ∈ K) (c : ℂ) :
    0 ≤ (P.second (t,z)).re + 4 * (star c * P.first (t,z)).re +
      2 * ‖c‖^2 * (P.value (t,z)).re + 2 * (P.error c (t,z)).re := by
  simp only [first,second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (P.value_eq hz),
    W_congr _ (P.value_eq hz),W_congr _ (P.A_eq hz),W_congr _ (P.C_eq hz),W_W_congr (P.A_eq hz),
    W_W_congr (P.B_eq hz)]
  exact Weighted.estimate (P.metric z hz) (P.beltrami z hz) c

theorem integrated (c : ℂ) :
    0 ≤ Weak.lap P.energy t + 4 * (star c * W hol (cx P.energy) t).re +
      2 * ‖c‖^2 * P.energy t + 2 * (total K (P.error c) t).re := by
  let b : ℂ := ↑(2 * ‖c‖^2 : ℝ)
  let d : ℂ := 4 * star c
  have iden (u v w y : ℂ) :
      (u + d*v + b*w + 2*y).re = u.re + 4 * (star c * v).re + 2 * ‖c‖^2 * w.re + 2 * y.re := by
    unfold b d
    rw [mul_assoc]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_num
  have hv := P.first_smooth.scale d
  have hw := P.value_smooth.scale b
  have hy := (P.error_smooth c).scale 2
  let J := P.second + d • P.first + b • P.value + (2:ℂ) • P.error c
  have hs : Along K J t := ((P.second_smooth.add hv).add hw).add hy
  have hn : 0 ≤ (total K J t).re := by
    change 0 ≤ Complex.reCLM (∫ z in K, J (t,z))
    rw [← Complex.reCLM.integral_comp_comm (hs.integrable P.compact)]
    refine setIntegral_nonneg P.compact.isClosed.measurableSet fun z hz => ?_
    change 0 ≤ (P.second (t,z) + d * P.first (t,z) + b * P.value (t,z) + 2 * P.error c (t,z)).re
    rw [iden]
    exact P.estimate hz c
  unfold J at hn
  rw [total_add P.compact ((P.second_smooth.add hv).add hw) hy,total_add P.compact (P.second_smooth.add hv) hw,
    total_add P.compact P.second_smooth hv,total_scale,total_scale,total_scale,iden,
    ← P.mixed_energy,← P.W_energy,mixed_cx P.energy_smooth,Complex.ofReal_re] at hn
  exact hn

end
end ZilberPink.Energy.Dirichlet.Weighted.Trials

/-! ## Bounds on the Laplacian and drift -/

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
