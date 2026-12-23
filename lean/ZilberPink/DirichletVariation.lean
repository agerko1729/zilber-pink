import ZilberPink.DirichletFamily
import ZilberPink.DirichletBoundary
import ZilberPink.DirichletReal

/-!
# First and second variation on a compact truncation

The Wirtinger operator is doubled, so the mixed parameter
derivative here is the real Laplacian.
-/

/-!
## Global scalar expressions for the variations
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

variable {r : ℕ} {K : Set ℂ} {t z : ℂ} {a b : Point → ℂ}

theorem Along.add (h : Along K a t) (k : Along K b t) : Along K (a+b) t := fun z hz => (h z hz).add (k z hz)
theorem Along.sub (h : Along K a t) (k : Along K b t) : Along K (a-b) t := fun z hz => (h z hz).sub (k z hz)
theorem Along.scale (h : Along K a t) (c : ℂ) : Along K (c • a) t := fun z hz => (h z hz).scale c

theorem W_W_congr (he : a =ᶠ[𝓝 (t,z)] b) (v w : Point × Point) :
    W v (W w a) (t,z) = W v (W w b) (t,z) :=
  W_congr _ ((eventually_eventually_nhds.mpr he).mono fun _ hh => W_congr w hh)

namespace Family

variable (P : Family r K t)

def first := W T P.value - W Z P.A

def second := mixed T P.value - (2:ℂ) • W (bar Z) P.C - W Z (W (bar T) P.A) + W (bar Z) (W (bar T) P.B)

theorem first_smooth : Along K P.first t := (P.value_smooth.W T).sub (P.A_smooth.W Z)

theorem second_smooth : Along K P.second t :=
  ((((P.value_smooth.W T).W (bar T)).sub ((P.C_smooth.W _).scale _)).sub
    ((P.A_smooth.W _).W _)).add ((P.B_smooth.W _).W _)

theorem first_eq (hz : z ∈ interior K) : P.first (t,z) =
    trPair (speed (P.H z) Z (t,z)) (shear (P.H z) P.μ T Z (t,z)) := by
  have hb := interior_subset hz
  rw [first,Pi.sub_apply,W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),
    W_density_shear (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz),add_sub_cancel_left]

theorem first_hopf (hz : z ∈ interior K) :
    P.first (t,z) - W (bar Z) P.B (t,z) = -(W T P.μ (t,z) * hopf (P.H z) Z (t,z)) := by
  have hb := interior_subset hz
  rw [first,Pi.sub_apply,W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),W_congr _ (P.B_eq hb),
    W_density (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz)]
  ring

theorem second_eq (hz : z ∈ interior K) : P.second (t,z) =
    2 * trPair (shearBar (P.H z) P.μ T Z (t,z)) (shear (P.H z) P.μ T Z (t,z)) +
      ric (P.H z) T Z (t,z) / 2 := by
  have hb := interior_subset hz
  simp only [second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (P.value_eq hb),
    W_congr _ (P.C_eq hb),W_W_congr (P.A_eq hb),W_W_congr (P.B_eq hb)]
  rw [mixed_density (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz)]
  ring

theorem estimate (hz : z ∈ interior K) (c : ℂ) :
    4 * (star c * P.first (t,z)).re ≤ (P.second (t,z)).re + 2 * ‖c‖^2 * (P.value (t,z)).re := by
  have hb := interior_subset hz
  simp only [first,second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (P.value_eq hb),
    W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),W_congr _ (P.C_eq hb),W_W_congr (P.A_eq hb),
    W_W_congr (P.B_eq hb)]
  exact density_estimate (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz) c

end Family

end
end ZilberPink.Energy.Dirichlet

/-! ## The variation inequality -/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

variable {K : Set ℂ} {t : ℂ} {a b : Point → ℂ}

theorem total_sub (hk : IsCompact K) (ha : Along K a t) (hb : Along K b t) :
    total K (a-b) t = total K a t - total K b t :=
  integral_sub (ha.integrable hk) (hb.integrable hk)

theorem total_add (hk : IsCompact K) (ha : Along K a t) (hb : Along K b t) :
    total K (a+b) t = total K a t + total K b t :=
  integral_add (ha.integrable hk) (hb.integrable hk)

theorem total_scale (c : ℂ) (a : Point → ℂ) : total K (c • a) t = c * total K a t :=
  integral_const_mul c _

namespace Family

variable {r : ℕ} (P : Family r K t)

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

theorem first_variation :
    (⟨Weak.partialDeriv 1 P.energy t,-Weak.partialDeriv Complex.I P.energy t⟩ : ℂ) =
      -(∫ z in K, W T P.μ (t,z) * hopf (P.H z) Z (t,z)) := by
  rw [← W_cx P.energy_smooth,P.W_energy,← integral_neg]
  have he := total_sub P.compact P.first_smooth (P.B_smooth.W (bar Z))
  rw [P.B_zero,sub_zero] at he
  rw [← he]
  exact integral_congr_ae (P.interior_ae.mono fun _ hz => P.first_hopf hz)

theorem second_variation :
    (Weak.lap P.energy t : ℂ) =
      ∫ z in K, 2 * trPair (shearBar (P.H z) P.μ T Z (t,z)) (shear (P.H z) P.μ T Z (t,z)) +
        ric (P.H z) T Z (t,z) / 2 := by
  rw [← mixed_cx P.energy_smooth,P.mixed_energy]
  exact integral_congr_ae (P.interior_ae.mono fun _ hz => P.second_eq hz)

include P in
private theorem re_nonneg (hs : Along K a t) (hn : ∀ᵐ z ∂volume.restrict K, 0 ≤ (a (t,z)).re) :
    0 ≤ (total K a t).re := by
  change 0 ≤ Complex.reCLM (∫ z in K, a (t,z))
  rw [← Complex.reCLM.integral_comp_comm (hs.integrable P.compact)]
  exact integral_nonneg_of_ae hn

theorem variation_inequality (hp : 0 < P.energy t) :
    2 * (Weak.partialDeriv 1 P.energy t ^ 2 + Weak.partialDeriv Complex.I P.energy t ^ 2) ≤
      P.energy t * Weak.lap P.energy t := by
  apply real_variation_inequality P.energy_smooth hp
  intro c
  let b : ℂ := ↑(2 * ‖c‖^2 : ℝ)
  let d : ℂ := 4 * star c
  have iden (u v w : ℂ) :
      (u + b*v - d*w).re = u.re + 2 * ‖c‖^2 * v.re - 4 * (star c * w).re := by
    unfold b d
    rw [mul_assoc]
    simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_num
  have hv := P.value_smooth.scale b
  have hw := P.first_smooth.scale d
  have hn : 0 ≤ (total K (P.second + b • P.value - d • P.first) t).re := by
    apply P.re_nonneg ((P.second_smooth.add hv).sub hw)
    filter_upwards [P.interior_ae] with z hz
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,iden]
    exact sub_nonneg.mpr (P.estimate hz c)
  rw [total_sub P.compact (P.second_smooth.add hv) hw,total_add P.compact P.second_smooth hv,
    total_scale,total_scale,iden,← P.mixed_energy,← P.W_energy] at hn
  exact sub_nonneg.mp hn

end Family

end
end ZilberPink.Energy.Dirichlet
