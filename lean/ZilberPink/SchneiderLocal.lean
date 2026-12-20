import ZilberPink.SchneiderQuadratic
import ZilberPink.SchneiderGrowth
import ZilberPink.CuspFaceLeading

/-!
# Passing from separation of periods to the modular invariant
-/

namespace ZilberPink.Schneider

open Filter Set RatioLog
open scoped Topology
noncomputable section

open Legendre CM Delta CuspBalance UpperHalfPlane ModularGroup

theorem principal_gain (C : ℝ) (d k : ℕ) : ∀ᶠ n : ℕ in atTop, C * cost d n^k < ‖modulus n‖ := by
  obtain ⟨D,hD,_,hp⟩ := estimate_domain 768
  filter_upwards [hp,growth_gain d Real.pi_pos (C+D) k] with n hn he
  have hd := le_mul_of_one_le_right hD (one_le_pow₀ (n:=k) (show 1 ≤ cost d n from b_one _))
  change |‖modulus n‖ - _| ≤ D at hn
  linarith only [he,hd,(abs_le.mp hn).1]

private theorem germ (c : ℂ) (τ : ℍ) :
    ∃ (l : ℕ) (D : ℝ), 0 < D ∧ ∀ᶠ z : ℂ in 𝓝 (τ:ℂ), D*‖z-τ‖^l ≤ ‖Delta.J z+768-c‖ := by
  let f := fun z => Delta.J z+768-c
  have ha : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.im} :=
    fun z hz => ((modular_J.analytic z hz).add analyticAt_const).sub analyticAt_const
  have hn : ¬ ∀ᶠ z in 𝓝 (τ:ℂ), f z = 0 := by
    intro h
    have he := ha.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0) (fun _ _ => analyticAt_const)
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h
    obtain ⟨x,hx,hx',hh⟩ := exists_jInvariant (c+1)
    have hi := Patch.covers hx hx'
    have hp := he ((Patch.pick x).positive_value hi)
    change Delta.J _+768-c = 0 at hp
    rw [J_patch _ hi,hh,add_sub_cancel_left] at hp
    exact one_ne_zero hp
  obtain ⟨l,g,hg,hg',he⟩ := (ha _ τ.im_pos).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hp := norm_pos_iff.mpr hg'
  refine ⟨l,‖g τ‖/2,half_pos hp,?_⟩
  filter_upwards [he,hg.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self hp))] with z hz hl
  change _ ≤ ‖f z‖
  rw [hz,norm_smul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left hl.le (by positivity)

def PeriodEstimates (c : ℂ) : Prop := ∀ τ : ℍ, Delta.J τ+768 = c → DegreeGap (τ:ℂ) 2

private theorem local_lower {c : ℂ} (h : PeriodEstimates c) (τ : ℍ) :
    ∃ (U : Set ℍ) (D : ℝ) (d l : ℕ), U ∈ 𝓝 τ ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ m ≤ n, ∀ z ∈ U, z ∈ fd → (z:ℂ) ∈ Points m → D ≤ (cost d n)^l * ‖Delta.J z+768-c‖ := by
  have ht : ContinuousAt (fun z : ℍ => (z:ℂ)) τ := by fun_prop
  by_cases he : Delta.J τ+768 = c
  · obtain ⟨d,hd⟩ := h τ he
    obtain ⟨l,D,hD,hg⟩ := germ c τ
    refine ⟨_,D,d,l,ht.eventually hg,hD,?_⟩
    filter_upwards [width_top.eventually hd] with n hn m hm z hz hf hp
    have he : (cost d n)⁻¹ ≤ ‖(z:ℂ)-τ‖ := hn z z.im_pos (bounded_reduced hm hp hf)
    have hh : 0 < cost d n := b_pos _
    have h₁ : 1 ≤ cost d n * ‖(z:ℂ)-τ‖ := by
      rw [← mul_inv_cancel₀ hh.ne']
      exact mul_le_mul_of_nonneg_left he hh.le
    calc
      _ ≤ D * (cost d n * ‖(z:ℂ)-τ‖)^l := le_mul_of_one_le_right hD.le (one_le_pow₀ h₁)
      _ = cost d n^l * (D*‖(z:ℂ)-τ‖^l) := by rw [mul_pow,mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  let D := ‖Delta.J τ+768-c‖/2
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have ha : ContinuousAt (fun z : ℍ => ‖Delta.J z+768-c‖) τ :=
    ((((modular_J.analytic _ τ.im_pos).continuousAt.comp ht).add continuousAt_const).sub continuousAt_const).norm
  refine ⟨_,D,0,0,ha.eventually (lt_mem_nhds (half_lt_self hp)),half_pos hp,?_⟩
  exact .of_forall fun _ _ _ _ hz _ _ => by rw [pow_zero,one_mul]; exact hz.le

theorem local_separation {c : ℂ} (h : PeriodEstimates c) (τ : ℍ) (k : ℕ) (A : ℝ) :
    ∃ U ∈ 𝓝 τ, ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, ∀ z ∈ U, z ∈ fd → (z:ℂ) ∈ Points m →
      A < ‖modulus n‖ * ‖Delta.J z+768-c‖^k := by
  obtain ⟨U,D,d,l,hU,hD,hl⟩ := local_lower h τ
  refine ⟨U,hU,?_⟩
  filter_upwards [hl,principal_gain (A/D^k) d (l*k)] with n hn ha m hm z hz hf hp
  have hh := pow_le_pow_left₀ hD.le (hn m hm z hz hf hp) k
  rw [mul_pow,← pow_mul] at hh
  rw [div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hD _)] at ha
  apply lt_of_mul_lt_mul_right _ (pow_nonneg (show 0 ≤ cost d n from (b_pos _).le) (l*k))
  linarith only [ha,mul_le_mul_of_nonneg_left hh (norm_nonneg (modulus n))]

end
end ZilberPink.Schneider
