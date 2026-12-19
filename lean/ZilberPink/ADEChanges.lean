import ZilberPink.ADEMoving
import ZilberPink.ADELimits

/-! # Rapid decay of analytic changes of frame -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter HodgeMinors Matrix
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {E F : GradedEnd w a}
  {Q : Matrix (Fin r) (Fin r) ℚ} {A H : ℂ → Mat r} {t s : α → ℂ}

theorem RapidM.transfer {x y : α → ℝ} {T : α → Mat r} (hf : RapidM l y T) (hy : Tendsto y l atTop)
    {c : ℝ} (h : Tendsto (fun b => x b / y b) l (𝓝 c)) : RapidM l x T := by
  intro i j k
  have ht := (((Complex.continuous_ofReal.tendsto c).comp h).pow k).mul (hf i j k)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hy.eventually (eventually_gt_atTop 0)] with b hb
  rw [Function.comp_apply,Complex.ofReal_div,← mul_assoc,← mul_pow,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]

theorem RapidM.moderate_one {x : α → ℝ} (hx : Tendsto x l atTop) {T : α → Mat r}
    (h : RapidM l x (fun b => T b - 1)) : ModerateM l x T := by
  have ht := h.zero.add_const 1
  simp only [sub_add_cancel,zero_add] at ht
  exact ModerateM.of_tendsto hx ht

theorem Disk.rapid (h : E.Disk Q A H) (ht : Tendsto t l (𝓝[≠] 0)) :
    RapidM l (fun b => y (t b)) (fun b => E.outChange A (t b) - 1) ∧
    RapidM l (fun b => y (t b)) (fun b => E.inChange A (t b) - 1) := by
  have hx := y_large ht
  have ha := (RapidM.analytic ht h.analytic).mul hx (ModerateM.const hx E.L⁻¹)
  have hi := (analytic_inv_frame_at (A := A 0) (h.center.symm ▸ E.det)).comp h.analytic
  have hb := (RapidM.analytic ht hi).left hx (ModerateM.const hx E.L)
  have hL := mul_nonsing_inv E.L (isUnit_iff_ne_zero.mpr E.det)
  constructor
  · simpa only [outChange,sub_mul,h.center,hL] using ha
  simpa only [inChange,Function.comp_apply,mul_sub,h.center,hL] using hb

theorem moderate_translated {T : α → Mat r} (ht : Tendsto t l (𝓝[≠] 0)) (hs : Tendsto s l (𝓝[≠] 0))
    {c : ℝ} (hr : Tendsto (fun b => y (t b) / y (s b)) l (𝓝 c))
    (hT : ModerateM l (fun b => y (s b)) T) :
    ModerateM l (fun b => y (s b)) (fun b => E.translated F (t b) (s b) (T b)) :=
  (((F.moderate_phase hs).2.mul (y_large hs) hT).mul (y_large hs) ((E.moderate_phase ht).1.transfer (y_large ht) hr))

theorem Match.comparable_error {e : α → RationalChange r} (h : E.Match F l t s e)
    {c : ℝ} (hc : 0 < c) (hr : Tendsto (fun b => y (t b) / y (s b)) l (𝓝 c)) :
    ∃ U : α → Mat r, (∀ᶠ b in l, U b ∈ E.filt F 0) ∧
      Tendsto (fun b => E.translated F (t b) (s b) (e b).l - U b) l (𝓝 0) := by
  obtain ⟨Q,A,H,B,K,ha,hb,he⟩ := h.disks
  let U := fun b => E.move F A B (t b) (s b) (e b).l
  refine ⟨U,?_,?_⟩
  · filter_upwards [he,(h.left.mono_right nhdsWithin_le_nhds).eventually ha.near_det,
      (h.right.mono_right nhdsWithin_le_nhds).eventually hb.near_det] with b he ht hs
    exact (moves_mem ht hs he).1
  have hr' : Tendsto (fun b => y (s b) / y (t b)) l (𝓝 c⁻¹) := by simpa only [inv_div] using hr.inv₀ hc.ne'
  have hu := moderate_translated (E := E) (F := F) h.left h.right hr (h.moderate hr).1
  have hy := y_large h.right
  have hL := (hb.rapid h.right).2
  have hR := (ha.rapid h.left).1.transfer (y_large h.left) hr'
  have ht := (RapidM.perturb hy hu (hR.moderate_one hy) hL hR).zero.neg
  simpa only [neg_zero,neg_sub,U,move] using ht

end ZilberPink.Coordinates.SplitLimit.GradedEnd
