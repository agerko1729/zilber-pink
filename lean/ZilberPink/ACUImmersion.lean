import ZilberPink.ACULogRank
import ZilberPink.FlatFlag
import ZilberPink.PolarizedSlice
import Mathlib.Analysis.Complex.Convex

/-!
# Immersion before taking the arithmetic quotient

A stationary logarithmic disk has constant Hodge projectors on
a high half-plane. Its peripheral monodromy then fixes a
polarized flag after taking a power, so has finite order.
-/

namespace ZilberPink.Coordinates.Variation.LogDisk

open HodgeMinors PuncturedLine SplitAnalytic FlatFlag Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {D : V.LogDisk p r f x T} {H : ℂ → Mat d}

private theorem exists_height {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), P t) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, b < z.im → P (Complex.exp (turn*z)) := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨t,ht,hi,ht'⟩ := (eventually_mem_nhdsWithin.and
    ((logCoord_im.eventually (eventually_gt_atTop 0)).and
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hε)))).exists
  refine ⟨(logCoord t).im,hi,fun z hz => hb ?_ (Complex.exp_ne_zero _)⟩
  rw [Metric.mem_ball]
  rw [dist_zero_right] at ht' ⊢
  refine lt_trans ?_ ht'
  rw [← exp_turn_logCoord ht,Complex.norm_exp,Complex.norm_exp,Real.exp_lt_exp]
  simp [turn,Complex.mul_re,Complex.mul_im]
  nlinarith only [Real.pi_pos,hz]

theorem Lift.constant_of_stationary (h : D.Lift H)
    (hz : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, flagRank V.label (D.moving t z) = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ z w : ℂ, b < z.im → b < w.im → ∀ p,
      step V.label (H z) p = step V.label (H w) p := by
  obtain ⟨b,hb,hh⟩ := exists_height (h.horizontal_moving.and hz)
  let U := {z : ℂ | b < z.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hc : IsPreconnected U := (convex_halfSpace_im_gt b).isPreconnected
  have hd (z : ℂ) (hz : z ∈ U) (p i j) :
      HasFDerivAt (fun s : ℂ => projector V.label (H s) p i j) (0 : ℂ →L[ℝ] ℂ) z := by
    have hr := hh z hz
    have hF := hr.1 z rfl
    have he := (flagRank_eq_zero_iff hF.flags.self_of_nhds.1).mp (hr.2 z)
    have ht : Tendsto (center z) (𝓝 0) (𝓝 z) := by
      simpa only [center_zero] using (analytic_center z).continuousAt.tendsto
    have hpol : ∀ᶠ s in 𝓝 (0 : Vec 1), Polarized V.weight V.label (V.Q x) ((H ∘ center z) s) :=
      (ht.eventually (ho.mem_nhds hz)).mono fun s hs => (h.shift.horizontal _ (hb.trans hs)).1
    have hp := hasFDerivAt_projector_zero hF hpol he p i j
    rw [← offset_self z] at hp
    have hs : AnalyticAt ℝ (offset z) z := (analytic_offset z).restrictScalars
    simpa only [Function.comp_def,center_offset,ContinuousLinearMap.zero_comp] using
      hp.comp z hs.differentiableAt.hasFDerivAt
  refine ⟨b,hb,fun z w hz hw p => ?_⟩
  have he : projector V.label (H z) p = projector V.label (H w) p := by
    ext i j
    exact ho.is_const_of_fderiv_eq_zero hc
      (fun t ht => (hd t ht p i j).differentiableAt.differentiableWithinAt)
      (fun _ ht => (hd _ ht p i j).fderiv) hz hw
  ext v
  rw [mem_step_iff_projector _ (h.shift.horizontal z (hb.trans hz)).1.basis,
    mem_step_iff_projector _ (h.shift.horizontal w (hb.trans hw)).1.basis,he]

theorem Lift.eventually_immersed (h : D.Lift H) (hT : T ∈ V.monodromyGroup x)
    (hi : ¬ IsOfFinOrder T) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      HorizontalFrame V.label (H ∘ center z) (D.moving t z) ∧ flagRank V.label (D.moving t z) = 1 := by
  rcases h.rank_dichotomy with h₀ | h₁
  · obtain ⟨b,hb,hb'⟩ := h.constant_of_stationary h₀
    let z : ℂ := (b+1)*Complex.I
    have hz : b < z.im := by simp [z]
    have hw : b < (z+1).im := by simpa using hz
    have he : (T ^ D.m).l * H (z+1) = H z := by
      rw [RationalChange.pow_l,← D.peripheral,h.shift.shift z (hb.trans hz),← mul_assoc,
        show NormedSpace.exp (-D.N) * NormedSpace.exp D.N = 1 by
          simpa [phase] using phase_neg_mul D.N 1,one_mul]
    let C : polarizedFrames V.weight V.label (V.Q x) :=
      ⟨_,(h.shift.horizontal (z+1) (hb.trans hw)).1.mem_polarizedFrames⟩
    have hfix : ∀ p, (T ^ D.m).l.mulVec '' step V.label C.val p = step V.label C.val p := by
      intro p
      change _ = step V.label (H (z+1)) p
      rw [step,← columnSpace_mul,show C.val = H (z+1) from rfl,he]
      exact hb' z (z+1) hz hw p
    have horder := PolarizedQuotient.isOfFinOrder_of_stabilizes (V.monodromyGroup x)
      (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_isometry γ)
      (fun _ ⟨γ,hγ⟩ => hγ ▸ V.transportChange_integral γ)
      C ((V.monodromyGroup x).pow_mem hT D.m) hfix
    exact (hi ((isOfFinOrder_pow.mp horder).resolve_right D.pos.ne')).elim
  filter_upwards [h.horizontal_moving,h₁] with t ht h₁ z hz
  exact ⟨ht z hz,h₁ z⟩

end ZilberPink.Coordinates.Variation.LogDisk
