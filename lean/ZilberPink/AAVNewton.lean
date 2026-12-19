import ZilberPink.AAVNorm
import ZilberPink.ZLBall

/-!
# Solving a negligible residual in a nearly normalized system

It suffices to check the derivative estimate along every
negligibly displaced sequence. No uniform bound for the
inverse function theorem neighborhood is assumed.
-/

namespace ZilberPink.Precision

open Filter Metric
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] {x : ℕ → E} {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem eventually_ball_of_negligible {R : ℕ → ℝ} (hR : NegligibleNorm l u g R) {P : ℕ → E → Prop}
    (h : ∀ w : ℕ → E, NegligibleNorm l u g (fun a => x a - w a) → ∀ᶠ a in l, P a (w a)) :
    ∀ᶠ a in l, ∀ w ∈ ball (x a) (R a), P a w := by
  classical
  have he (a) : ∃ w, ‖x a - w‖ ≤ ‖R a‖ ∧ (P a w → ∀ z ∈ ball (x a) (R a), P a z) := by
    by_cases ha : ∀ z ∈ ball (x a) (R a), P a z
    · exact ⟨x a,by simp,fun _ => ha⟩
    push Not at ha
    obtain ⟨w,hw,ha⟩ := ha
    rw [mem_ball,dist_comm,dist_eq_norm] at hw
    exact ⟨w,hw.le.trans (le_abs_self _),fun h => (ha h).elim⟩
  choose w hw hp using he
  exact (h w (hR.of_le (.of_forall hw))).mono fun a => hp a

variable [NormedSpace ℂ E] [CompleteSpace E]

theorem exists_zero_near {F : E → E} {x : E}
    (h : ∀ w ∈ ball x (4*‖F x‖), DifferentiableAt ℂ F w ∧
      ‖fderiv ℂ F w - ContinuousLinearMap.id ℂ E‖ ≤ 1/2) :
    ∃ y, F y = 0 ∧ ‖x-y‖ ≤ 4*‖F x‖ := by
  by_cases hn : F x = 0
  · exact ⟨x,hn,by simp⟩
  letI : Nontrivial E := ⟨⟨F x,0,hn⟩⟩
  let R := ‖F x‖
  have hr : 0 < R := norm_pos_iff.mpr hn
  let D := ball x (4*R)
  let I := ContinuousLinearEquiv.refl ℂ E
  have hi : ‖I.symm.toContinuousLinearMap‖₊ = 1 := ContinuousLinearMap.nnnorm_id
  have hc : Subsingleton E ∨ (1/2 : ℝ≥0) < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    right
    rw [hi]
    norm_num
  have hf : ApproximatesLinearOn F I.toContinuousLinearMap D (1/2) := by
    intro a ha b hb
    exact Convex.norm_image_sub_le_of_norm_fderiv_le' (fun w hw => (h w hw).1)
      (fun w hw => (h w hw).2) (convex_ball _ _) hb ha
  let H := hf.toOpenPartialHomeomorph F D hc isOpen_ball
  have htar : closedBall (F x) R ⊆ H.target := by
    have he := hf.closedBall_subset_target hc isOpen_ball (by positivity : 0 ≤ 2*R)
      (closedBall_subset_ball (by linarith : 2*R < 4*R))
    rw [hi] at he
    convert he using 2
    norm_num
    ring
  have hz := htar (show (0 : E) ∈ closedBall (F x) R by simp [R])
  have hw : dist (H.symm 0) x < 4*R := H.map_target hz
  rw [dist_comm,dist_eq_norm] at hw
  exact ⟨H.symm 0,H.right_inv hz,hw.le⟩

theorem exists_negligible_zero {F : ℕ → E → E} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (he : NegligibleNorm l u g (fun a => F a (x a)))
    (h : ∀ w : ℕ → E, NegligibleNorm l u g (fun a => x a - w a) → ∀ᶠ a in l,
      DifferentiableAt ℂ (F a) (w a) ∧ ‖fderiv ℂ (F a) (w a) - ContinuousLinearMap.id ℂ E‖ ≤ 1/2) :
    ∃ y : ℕ → E, NegligibleNorm l u g (fun a => x a - y a) ∧ ∀ᶠ a in l,
      F a (y a) = 0 ∧ ‖x a - y a‖ ≤ 4*‖F a (x a)‖ := by
  classical
  let R := fun a => 4*‖F a (x a)‖
  have hR : NegligibleNorm l u g R :=
    NegligibleNorm.of_mul hu (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := (4 : ℝ)))) he
      (.of_forall (fun _ => by simp [R]))
  let P := fun a w => F a w = 0 ∧ ‖x a - w‖ ≤ R a
  let y := fun a => if h : ∃ w, P a w then h.choose else x a
  have hy : ∀ᶠ a in l, P a (y a) := by
    let D := fun a w => DifferentiableAt ℂ (F a) w ∧ ‖fderiv ℂ (F a) w - ContinuousLinearMap.id ℂ E‖ ≤ 1/2
    filter_upwards [eventually_ball_of_negligible (x := x) (P := D) hR h] with a ha
    have hh : ∃ w, P a w := exists_zero_near ha
    rw [show y a = hh.choose from dif_pos hh]
    exact hh.choose_spec
  exact ⟨y,hR.of_le (hy.mono fun _ h => h.2.trans (le_abs_self _)),hy⟩

end ZilberPink.Precision
