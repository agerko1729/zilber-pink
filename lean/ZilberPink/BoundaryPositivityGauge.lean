import ZilberPink.PlaneComparisonRegular
import ZilberPink.ADCMeromorphic

/-! A single-valued horizontal isomorphism between normalized
logarithmic connections extends invertibly over the puncture. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Filter Matrix LogDegree Fuchsian Fuchsian.DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {p : ℂ} {A B F : ℂ → Mat r}

theorem nilpotent_spectrum {T : Mat r} (h : IsNilpotent T) : UnitSpectrum T := by
  intro v c hv he
  have hp (n : ℕ) : (T^n).mulVec v = c^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]
  have hc : c = 0 := by
    obtain ⟨n,hn⟩ := h
    by_contra hz
    exact smul_ne_zero (pow_ne_zero _ hz) hv ((hp n).symm.trans (by rw [hn,zero_mulVec]))
  exact ⟨0,le_rfl,zero_lt_one,by simpa using hc⟩

theorem normal_logFrame (h : NormalAt A p) : Fuchsian.LogFrameAt A p := by
  obtain ⟨U,hU,_,he⟩ := h
  apply logFrameAt_of_bound (K:=‖U p‖+1)
  filter_upwards [he,(hU.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).filter_mono
    nhdsWithin_le_nhds] with z he hz
  rw [←norm_smul,he]
  exact hz.le

theorem removable_comparison (ha : NormalAt A p) (hb : NormalAt B p)
    (hf : ∀ᶠ z in 𝓝[≠] p, Between A B F z) :
    ∃ H : ℂ → Mat r, AnalyticAt ℂ H p ∧ H =ᶠ[𝓝[≠] p] F :=
  removable_horizontal ha hb hf
    ((powerBoundAt_of_logFrames (normal_logFrame ha) (normal_logFrame hb) hf).meromorphicAt
      (hf.mono fun _ h => h.differentiableAt))

theorem removable_isomorphism (ha : NormalAt A p) (hb : NormalAt B p)
    (hf : ∀ᶠ z in 𝓝[≠] p, Between A B F z) (hd : ∀ᶠ z in 𝓝[≠] p, (F z).det ≠ 0) :
    ∃ H : ℂ → Mat r, AnalyticAt ℂ H p ∧ (H p).det ≠ 0 ∧ H =ᶠ[𝓝[≠] p] F := by
  obtain ⟨H,hH,he⟩ := removable_comparison ha hb hf
  have hi : ∀ᶠ z in 𝓝[≠] p, Between B A (fun t => (F t)⁻¹) z := by
    filter_upwards [hd,hf] with z hd hf
    apply (inverse_derivative hf hd).congr_deriv
    have hu := isUnit_iff_ne_zero.mpr hd
    simp only [mul_sub,sub_mul,neg_mul,mul_assoc,(F z).mul_nonsing_inv hu,mul_one,
      (F z).nonsing_inv_mul_cancel_left _ hu,neg_sub_neg]
  obtain ⟨G,hG,hg⟩ := removable_comparison hb ha hi
  refine ⟨H,hH,det_ne_zero_of_right_inverse (B:= G p) ?_,he⟩
  have hh : ∀ᶠ z in 𝓝[≠] p, H z * G z = 1 := by
    filter_upwards [he,hg,hd] with z hu hv hd
    rw [hu,hv,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  exact tendsto_nhds_unique_of_frequently_eq
    ((hH.continuousAt.mul hG.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hh.frequently

end
end ZilberPink.Coordinates.BoundaryPositivity
