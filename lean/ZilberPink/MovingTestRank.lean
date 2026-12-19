import ZilberPink.MovingTestRecovery
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Testing the image of a nearby linear map

A fixed annihilator of the image of a linear map is
uniformly small on the unit vectors in the image of
each nearby map of no higher rank.
-/

namespace ZilberPink.Coordinates.WeightDescent

open Filter Module
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem small_on_nearby_range (A P : E →L[ℂ] E) (hp : ∀ v, P (A v) = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in 𝓝 A, finrank ℂ L.toLinearMap.range ≤ finrank ℂ A.toLinearMap.range →
      ∀ v, ‖P (L v)‖ ≤ ε * ‖L v‖ := by
  let R := A.toLinearMap.range
  obtain ⟨S,hS⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective A.toLinearMap.range_rangeRestrict
  let T : R →L[ℂ] E := S.toContinuousLinearMap
  let B := fun L : E →L[ℂ] E => L.comp T
  have hB : B A = R.subtypeL := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hS x)
  have hP : P.comp (B A) = 0 := by ext x;exact hp (T x)
  have hc : Continuous B := continuous_id.clm_comp continuous_const
  letI : NormedAddCommGroup (R →L[ℂ] E) := inferInstance
  have hd : Continuous (fun L => ‖B L - R.subtypeL‖) := (hc.sub (continuous_const (y := R.subtypeL))).norm
  have hd' : Continuous (fun L => ‖P.comp (B L)‖) := ((continuous_const (y := P)).clm_comp hc).norm
  have ha : ‖B A - R.subtypeL‖ < 1/2 := by rw [hB,sub_self,ContinuousLinearMap.opNorm_zero];norm_num
  have hb : ‖P.comp (B A)‖ < ε/2 := by rw [hP,ContinuousLinearMap.opNorm_zero];exact half_pos he
  filter_upwards [(hd.tendsto A).eventually (gt_mem_nhds ha),(hd'.tendsto A).eventually (gt_mem_nhds hb)] with L h₁ h₂ hr
  have hnorm (x : R) : ‖x‖ ≤ 2 * ‖B L x‖ := by
    have h := ((B L - R.subtypeL).le_opNorm x).trans (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg x))
    change ‖B L x - x.val‖ ≤ (1/2 : ℝ) * ‖x‖ at h
    have hg := norm_sub_norm_le x.val (B L x)
    rw [norm_sub_rev] at hg
    change ‖x‖ - ‖B L x‖ ≤ ‖B L x - x.val‖ at hg
    linarith only [h,hg]
  have hi : Function.Injective (B L).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    have hh := hnorm x
    change B L x = 0 at hx
    rw [hx,norm_zero,mul_zero] at hh
    exact norm_le_zero_iff.mp hh
  have hR : (B L).toLinearMap.range = L.toLinearMap.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact ⟨T x,rfl⟩
    rw [LinearMap.finrank_range_of_inj hi]
    exact hr
  intro v
  obtain ⟨x,hx⟩ := hR.ge (LinearMap.mem_range_self L.toLinearMap v)
  change B L x = L v at hx
  rw [← hx]
  calc
    _ ≤ ‖P.comp (B L)‖ * ‖x‖ := (P.comp (B L)).le_opNorm _
    _ ≤ (ε/2) * (2*‖B L x‖) := mul_le_mul h₂.le (hnorm x) (norm_nonneg _) (half_pos he).le
    _ = _ := by ring

end ZilberPink.Coordinates.WeightDescent
