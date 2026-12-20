import ZilberPink.HiggsGermGrowth
import ZilberPink.HiggsGermEnd
import ZilberPink.HodgeResidueMap

/-!
# Ramified logarithmic frames for the endomorphism system
-/

namespace ZilberPink.Coordinates

open Matrix Filter HodgeMinors PuncturedLine AffineLine PlaneVariation Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace HiggsGerm

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}

theorem horizontal_end (h : ∀ z ∈ upper, HorizontalAt w a Q H z) :
    ∀ z ∈ upper, HorizontalAt 0 (EndHodge.label a) (EndHodge.form Q) (EndHodge.action ∘ H) z := by
  intro z hz
  obtain ⟨hb,F,hF⟩ := h z hz
  refine ⟨EndHodge.polarized hb,EndHodge.action ∘ F,EndHodge.horizontalFrame hF ?_⟩
  have he : ∀ᶠ x in 𝓝 z, x ∈ upper := Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
  rw [← center_zero z] at he
  exact ((analytic_center z).continuousAt.eventually he).mono fun _ hx => (h _ hx).1.basis

theorem slow_frame {F : ℂ → ℂ → Mat r} (h : LogPolynomial.Frame F) :
    Slow (fun t => ‖EndHodge.pack (F t (logCoord t))‖) := by
  obtain ⟨C,l,hC⟩ := h.polynomial_bound
  have hL := logCoord_growth (l := 𝓝[≠] (0:ℂ)) (t := id) nhdsWithin_le_nhds self_mem_nhdsWithin
  refine ⟨C,l,by positivity,?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds,hL.large.eventually (eventually_ge_atTop 1)] with t ht hl
  refine ⟨norm_nonneg _,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  exact (ht (logCoord t) hl _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) l) (by positivity))

private theorem frame_neg_phase {N : Mat r} (hn : IsNilpotent N) :
    LogPolynomial.Frame (fun _ z => phase N (-z)) := by
  have hh (z : ℂ) : phase N (-z) = phase (-N) z := by
    unfold phase
    rw [neg_smul,smul_neg]
  simp only [hh]
  exact LogPolynomial.Frame.exp_nilpotent hn.neg

private theorem frame_pos_phase {N : Mat r} (hn : IsNilpotent N) :
    LogPolynomial.Frame (fun _ z => phase N z) := LogPolynomial.Frame.exp_nilpotent hn

private theorem frame_holomorphic {F : ℂ → Mat r} (hf : AnalyticAt ℂ F 0) :
    LogPolynomial.Frame (fun t _ => F t) :=
  LogPolynomial.Frame.analytic (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j)

theorem slow_twist {F : ℂ → Mat r} {N : Mat r} (hn : IsNilpotent N) (hf : AnalyticAt ℂ F 0) :
    Slow (fun t => ‖EndHodge.pack (phase N (-logCoord t) * F t * phase N (logCoord t))‖) := by
  have he := (frame_neg_phase hn).mul (frame_holomorphic hf)
  have hg := he.mul (frame_pos_phase hn)
  have hk := slow_frame hg
  exact hk

end HiggsGerm

namespace Variation.EndBasis

variable {P : Finset ℂ} {q : Pole P} {r : ℕ} {V : Variation (model P) r} (E : V.EndBasis (line P) q)

def place (t : ℂ) := q.back (q.scale*t^E.G.D.m)
def ramified (t : ℂ) := E.B (E.place t) * E.G.D.P t
def marker (t : ℂ) := E.G.A (logParameter E.G.k E.G.D.m (Complex.log t))
def half := V.flatFrame ((line P ∘ q.back) ∘ param 0 q.radius.r E.G.k) E.G.A

variable {t : ℂ}

theorem ramified_det (ht : t ≠ 0) : (E.ramified t).det ≠ 0 := by
  rw [ramified,det_mul]
  exact mul_ne_zero (E.det _) (E.G.D.P_det ht)

theorem marker_path (ht : t ≠ 0) (hn : ‖t‖ ≤ 1) :
    ∃ γ : Path ((model P).point (line P (E.place t))) ((model P).point E.x), V.transportChange γ = E.marker t ∧
      (V.transportedFrame γ).val = diskFrame E.half E.G.k E.G.D.m t := by
  have hp := E.G.bounds.ramified.pos
  let z := logParameter E.G.k E.G.D.m (Complex.log t)
  have hz : z ∈ upper := logParameter_mem hp _ (by rwa [Complex.exp_log ht])
  have he : ((line P ∘ q.back) ∘ param 0 q.radius.r E.G.k) z = line P (E.place t) := by
    simp only [z,Function.comp_apply,param_logParameter _ _ hp.ne',Complex.exp_log ht,powerDisk,zero_add]
    rfl
  have hk := (E.G.flat z hz).1
  rw [he] at hk
  obtain ⟨γ,hγ⟩ := hk
  refine ⟨γ,hγ,?_⟩
  change (V.transportChange γ).l * V.H _ _ = (E.G.A z).l * V.H _ _
  rw [hγ]
  exact congrArg (fun y => (E.G.A z).l * V.H y y) he.symm

theorem marker_ramified (ht : t ≠ 0) (hn : ‖t‖ ≤ 1) :
    (E.marker t).l * E.ramified t = phase E.G.D.N (-logCoord t) := by
  let m := E.G.D.m
  let z := (m:ℂ)*Complex.log t
  have hz : Complex.exp z = t^m := by rw [show z = _ from rfl,Complex.exp_nat_mul,Complex.exp_log ht]
  have hd := E.G.atLog_eq (pow_ne_zero m ht) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn) hz
  have hu : (E.B (E.place t))⁻¹ = E.G.atLog z := by
    rw [B,Function.comp_apply,place,q.param_back,mul_div_cancel_left₀ _ q.scale_ne,E.G.inv_diskBasis,hd]
  have he : (E.B (E.place t))⁻¹ = E.G.D.P t * phase E.G.D.N (logCoord t) * (E.marker t).l := by
    rw [hu,LogPuncture.atLog,show turn⁻¹*z = m*logCoord t by unfold z logCoord; ring,E.G.D.phase_power,
      logCoord,mul_inv_cancel_left₀ turn_ne,Complex.exp_log ht]
    have hk : logParameter E.G.k 1 z = logParameter E.G.k m (Complex.log t) := by
      unfold z logParameter
      push_cast
      ring
    rw [hk]
    rfl
  let U := E.G.D.P t
  let W := phase E.G.D.N (logCoord t)
  have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr (E.G.D.P_det ht)
  have hB : IsUnit (E.B (E.place t)).det := isUnit_iff_ne_zero.mpr (E.det _)
  have hh : U * (W * ((E.marker t).l * E.ramified t)) = U := by
    rw [← mul_assoc,← mul_assoc,← he,ramified,nonsing_inv_mul_cancel_left _ _ hB]
  have hk := congrArg (fun A => U⁻¹ * A) hh
  dsimp only at hk
  rw [nonsing_inv_mul_cancel_left _ _ hU,nonsing_inv_mul _ hU] at hk
  have hv := congrArg (fun A => phase E.G.D.N (-logCoord t) * A) hk
  dsimp only at hv
  rwa [← mul_assoc,phase_neg_mul,one_mul,mul_one] at hv

end Variation.EndBasis
end
end ZilberPink.Coordinates
