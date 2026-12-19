import ZilberPink.LegendreRecenter

/-!
# Recovering a rational period match at the original center
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph Metric

def RationalCorresponds (x : ℂ) (y : ℂ → ℂ) : Prop :=
  ∃ e : RationalChange 2,
    ∀ᶠ t in 𝓝 0, Matches e.l ((Patch.pick x).value (x+t)) ((Patch.pick (y 0)).value (y t))

private theorem rational_transition {i j : Patch} {z : ℂ} (hi : z ∈ i.region) (hj : z ∈ j.region) :
    ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 z, Matches e.l (j.value t) (i.value t) := by
  let A := Patch.transition i j z
  let f := Int.castRingHom ℂ
  let V := (A : Patch.ZMat).map f
  let W := (A⁻¹ : Patch.G).val.map f
  have he : V*W = 1 := by
    unfold V W
    rw [← Matrix.map_mul,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]
    simp
  let e : RationalChange 2 := ⟨V,W,he,mul_eq_one_comm.mp he,
    fun i j => ⟨(A:Patch.ZMat) i j,by simp [V,f]⟩,fun i j => ⟨(A⁻¹ : Patch.G).val i j,by simp [W,f]⟩⟩
  refine ⟨e,?_⟩
  filter_upwards [i.isOpen.mem_nhds hi,j.isOpen.mem_nhds hj,Patch.near_transition hi hj] with t hu hv ht
  have h := Patch.mobius hu hv
  rw [ht] at h
  exact h

private theorem recover {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    ∀ᶠ u in 𝓝 0, ∀ T : Mat 2, (∀ᶠ t in 𝓝 u, Matches T (f t) (g t)) →
      ∀ᶠ t in 𝓝 0, Matches T (f t) (g t) := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with u hu T h
  have ha : AnalyticOnNhd ℂ (fun t => T 0 0 * f t + T 0 1) (ball 0 r) :=
    fun t ht => (analyticAt_const.mul (he ht).1).add analyticAt_const
  have hb : AnalyticOnNhd ℂ (fun t => g t * (T 1 0 * f t + T 1 1)) (ball 0 r) :=
    fun t ht => (he ht).2.mul ((analyticAt_const.mul (he ht).1).add analyticAt_const)
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected hu h
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with t ht
  exact hh ht

variable {x : ℂ} {y : ℂ → ℂ} (hx : x ∉ twice) (hy : y 0 ∉ twice) (ha : AnalyticAt ℂ y 0)

include hx hy ha in
theorem RationalCorresponds.recover :
    ∀ᶠ u in 𝓝 0, x+u ∉ twice → y u ∉ twice →
      RationalCorresponds (x+u) (fun t => y (u+t)) → RationalCorresponds x y := by
  have hf : AnalyticAt ℂ (fun t : ℂ => (Patch.pick x).value (x+t)) 0 :=
    ((Patch.pick _).analytic_value (mem_pick hx)).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hg : AnalyticAt ℂ (fun t => (Patch.pick (y 0)).value (y t)) 0 :=
    ((Patch.pick _).analytic_value (mem_pick hy)).comp ha
  have h₁ : ∀ᶠ t in 𝓝 x, t ∈ (Patch.pick x).region := (Patch.pick x).isOpen.mem_nhds (mem_pick hx)
  have h₂ := ha.continuousAt.tendsto.eventually ((Patch.pick _).isOpen.mem_nhds (mem_pick hy))
  filter_upwards [Legendre.recover hf hg,(translate x).mp h₁,h₂,ha.eventually_analyticAt]
    with u hc hu hv hw hux huy he
  obtain ⟨T,hT⟩ := he
  obtain ⟨U,hU⟩ := rational_transition (mem_pick hux) hu
  obtain ⟨V,hV⟩ := rational_transition hv (mem_pick huy)
  have h : ∀ᶠ t in 𝓝 u, Matches T.l ((Patch.pick (x+u)).value (x+t)) ((Patch.pick (y u)).value (y t)) := by
    apply (translate u).mpr
    simpa only [add_assoc,add_zero] using hT
  refine ⟨V.comp (T.comp U),hc _ ?_⟩
  filter_upwards [((continuous_const_add x).tendsto u).eventually hU,hw.continuousAt.tendsto.eventually hV,h]
    with w hU hV hT
  exact hV.compose (hT.compose hU)

end
end ZilberPink.Legendre
