import ZilberPink.RemovableFamily
import ZilberPink.ExtensionGeometryFrame
import ZilberPink.LowFamilySegments
import ZilberPink.LiftWallFrame

/-!
# Extending a continuous horizontal filtration across lower-dimensional images

This extends the argument of ExtensionGeometryFrame using
removability in the lower triangular coordinates and density
for the equations on derivatives.
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Set Filter Matrix LowerGauge LowerDimension WeightEstimate
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec d → Mat r} {x : Vec d} {S : Set (Vec d)}

theorem horizontal_of_filter {l : Filter (Vec d)} [l.NeBot] (hl : l ≤ 𝓝 0)
    (h : ∀ᶠ y in l, MarkedAt w a Q H y)
    (ha : AnalyticAt ℂ F 0) (hf : ∀ᶠ y in 𝓝 0, (F y).det ≠ 0 ∧ ∀ p, step a (F y) p = step a (H y) p) :
    HorizontalFrame a H F := by
  have hg (i j) : AnalyticAt ℂ (fun t => F t i j) 0 := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j
  have hn := hf.self_of_nhds.1
  have hs : ∀ᶠ y in l, HorizontalFrame a (fun t => H (y+t)) (fun t => F (y+t)) := by
    filter_upwards [h,ha.eventually_analyticAt.filter_mono hl,
      hf.eventually_nhds.filter_mono hl] with y hy ha hf
    obtain ⟨B,hB⟩ := hy.2
    have he : AnalyticAt ℂ (fun t => y+t) 0 := analyticAt_const.fun_add analyticAt_id
    have ht : Tendsto (fun t => y+t) (𝓝 0) (𝓝 y) := by simpa only [add_zero] using he.continuousAt.tendsto
    exact hB.change_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (ha.comp_of_eq he (add_zero y)) i) j)
      (ht.eventually hf)
  refine ⟨hg,hf,fun v j => ?_⟩
  apply (mem_step_iff a (F 0) (isUnit_iff_ne_zero.mpr hn) _ _).mpr
  intro i hi
  let u := fun t => ∑ k, (F t)⁻¹ i k * fderiv ℂ (fun s => F s k j) t v
  have hc : ContinuousAt u 0 := tendsto_finsetSum _ fun k _ =>
    (analytic_inverse_frame hg hn i k).continuousAt.mul ((hg k j).fderiv.continuousAt.clm_apply continuousAt_const)
  have he : ∀ᶠ y in l, u y = 0 := by
    filter_upwards [hs] with y hy
    have hh := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hy.flags.self_of_nhds.1) _ _).mp (hy.horizontal v j) i hi
    change ∑ k, (F (y + 0))⁻¹ i k * fderiv ℂ (fun s => F (y+s) k j) 0 v = 0 at hh
    have hs (k : Fin r) : fderiv ℂ (fun s => F (y+s) k j) 0 = fderiv ℂ (fun s => F s k j) y := by
      rw [fderiv_comp_add_left (f := fun s => F s k j),add_zero]
    simpa only [add_zero,hs] using hh
  exact isClosed_singleton.mem_of_tendsto (hc.tendsto.mono_left hl) he

private theorem analytic_coordinates_of_small (hS : Small d S)
    (h : ∀ᶠ y in 𝓝[Sᶜ] (0 : Vec d), MarkedAt w a Q H y)
    {B : Mat r} (hB : Polarized w a Q B) {C : Vec d → Mat r} (hC₀ : C 0 = B)
    (hC : ∀ᶠ y in 𝓝 0, ContinuousAt C y)
    (hflags : ∀ᶠ y in 𝓝 0, (C y).det ≠ 0 ∧ ∀ p, step a (C y) p = step a (H y) p) :
    ∃ F : Vec d → Mat r, AnalyticAt ℂ F 0 ∧
      ∀ᶠ y in 𝓝 0, (F y).det ≠ 0 ∧ ∀ p, step a (F y) p = step a (H y) p := by
  let A := sliceCoordinates a B
  have ha : AnalyticAt ℂ A B := analytic_sliceCoordinates a hB.basis
  let P := fun T => (A T).det ≠ 0 ∧ (∀ j k, a k ≤ a j → A T j k = (1 : Mat r) j k) ∧
    ∀ p, step a (B * A T) p = step a T p
  have hP : ∀ᶠ T in 𝓝 B, P T := eventually_sliceCoordinates a hB.basis
  have hu := (hC₀ ▸ hC.self_of_nhds.tendsto).eventually (ha.eventually_analyticAt.and hP.eventually_nhds)
  let G := A ∘ C
  have hGc : ∀ᶠ y in 𝓝 0, ContinuousAt G y := (hu.and hC).mono fun _ hy => hy.1.1.continuousAt.comp hy.2
  have hGa : ∀ᶠ y in 𝓝[Sᶜ] (0 : Vec d), AnalyticAt ℂ G y := by
    filter_upwards [h,(hu.and hflags).eventually_nhds.filter_mono nhdsWithin_le_nhds] with y hy hnear
    obtain ⟨F,hF⟩ := hy.2
    have hflag : HorizontalFrame a (fun t => C (y+t)) F := by
      refine ⟨hF.analytic,?_,hF.horizontal⟩
      have hd : Tendsto (fun t => y+t) (𝓝 0) (𝓝 y) := by
        simpa only [add_zero] using (show Continuous (fun t => y+t) by fun_prop).tendsto 0
      filter_upwards [hF.flags,hd.eventually hnear] with t hf hh
      exact ⟨hf.1,fun p => (hf.2 p).trans (hh.2.2 p).symm⟩
    obtain ⟨L,he,hL,_⟩ := hflag.normalized (by simpa using hnear.self_of_nhds.2.1)
    let R := fun t => L (t-y)
    have hR : R y = C y := by simp [R,he]
    have hL' : AnalyticAt ℂ L 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hL.analytic i)
    have hs : AnalyticAt ℂ (fun t => t-y) y := analyticAt_id.fun_sub analyticAt_const
    have hR' : AnalyticAt ℂ R y := hL'.comp_of_eq hs (sub_self y)
    apply (hnear.self_of_nhds.1.1.comp_of_eq hR' hR).congr
    have hT : Tendsto (fun t => t-y) (𝓝 y) (𝓝 0) := by simpa only [sub_self] using hs.continuousAt.tendsto
    filter_upwards [hnear,hT.eventually hL.flags,
      hR'.continuousAt.tendsto.eventually (hR.symm ▸ hnear.self_of_nhds.1.2)] with t ht hL hR
    have hm (p) : step a (R t) p = step a (C t) p := by simpa only [add_sub_cancel] using hL.2 p
    have hP := ht.1.2.self_of_nhds
    exact eq_of_lower_step_eq hB.basis hR.1 hP.1 hR.2.1 hP.2.1
      (fun p => (hR.2.2 p).trans ((hm p).trans (hP.2.2 p).symm))
  have hG : AnalyticAt ℂ G 0 := hS.analyticAt_removable hGc (eventually_nhdsWithin_iff.mp hGa)
  have hg (i j) : AnalyticAt ℂ (fun y => G y i j) 0 := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hG i) j
  let F := fun y => B * G y
  have hfa : AnalyticAt ℂ F 0 := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    change AnalyticAt ℂ (fun y => ∑ k, B i k * G y k j) 0
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul (hg k j)
  refine ⟨F,hfa,?_⟩
  filter_upwards [hu,hflags] with y hu hf
  have hk := hu.2.self_of_nhds
  exact ⟨by rw [show F y = B * A (C y) from rfl,det_mul]; exact mul_ne_zero hB.basis hk.1,
    fun p => (hk.2.2 p).trans (hf.2 p)⟩

theorem frame_of_small (hS : Small d S)
    (h : ∀ᶠ y in 𝓝 (0 : Vec d), y ∉ S → MarkedAt w a Q H y)
    (hp : ∀ᶠ y in 𝓝 0, Polarized w a Q (H y))
    (hc : ∀ᶠ y in 𝓝 0, ContinuousAt (fun t => parts a (H t)) y) :
    ∃ F, HorizontalFrame a H F := by
  let B := H 0
  have hB : Polarized w a Q B := hp.self_of_nhds
  let T := fun y => align a (parts a (H y)) (parts a B)
  let C := fun y => T y * B
  have hT : Continuous (fun P => align a P (parts a B)) :=
    (continuous_align a).comp (continuous_id.prodMk continuous_const)
  have ht : ∀ᶠ y in 𝓝 0, ContinuousAt T y := hc.mono fun _ hy => hT.continuousAt.comp hy
  have h₀ : T 0 = 1 := (splits_parts hB).align_self
  have hC₀ : C 0 = B := by simp [C,h₀]
  have hC : ∀ᶠ y in 𝓝 0, ContinuousAt C y := ht.mono fun _ hy => hy.mul continuousAt_const
  have hflags : ∀ᶠ y in 𝓝 0, (C y).det ≠ 0 ∧ ∀ p, step a (C y) p = step a (H y) p := by
    filter_upwards [hp,(continuous_id.matrix_det.continuousAt.comp ht.self_of_nhds).eventually_ne
      (show (T 0).det ≠ 0 by simp [h₀])] with y hy hd
    change (T y).det ≠ 0 at hd
    have hd' : (C y).det ≠ 0 := by rw [show C y = T y * B from rfl,det_mul]; exact mul_ne_zero hd hB.basis
    have he : parts a (C y) = parts a (H y) := (splits_parts hy).parts_align hB hd
    exact ⟨hd',steps_eq_of_parts hd' hy.basis he⟩
  letI := mem_closure_iff_nhdsWithin_neBot.mp (hS.dense_complement 0)
  have hh : ∀ᶠ y in 𝓝[Sᶜ] (0 : Vec d), MarkedAt w a Q H y := eventually_nhdsWithin_iff.mpr h
  obtain ⟨F,hF,he⟩ := analytic_coordinates_of_small hS hh hB hC₀ hC hflags
  exact ⟨F,horizontal_of_filter nhdsWithin_le_nhds hh hF he⟩

theorem markedAt_of_small (hS : Small d S)
    (h : ∀ᶠ y in 𝓝 x, y ∉ S → MarkedAt w a Q H y)
    (hp : ∀ᶠ y in 𝓝 x, Polarized w a Q (H y))
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt (fun t => parts a (H t)) y) : MarkedAt w a Q H x := by
  let v := fun t : Vec d => x+t
  have hv (t) : AnalyticAt ℂ v t := analyticAt_const.fun_add analyticAt_id
  have ht : Tendsto v (𝓝 0) (𝓝 x) := by simpa only [v,add_zero] using (hv 0).continuousAt.tendsto
  have hs : Small d (v ⁻¹' S) := by
    apply (hS.project (f:=fun y => y-x) (fun _ => analyticAt_id.fun_sub analyticAt_const)).subset
    exact fun t h => ⟨v t,h,by simp [v]⟩
  refine ⟨hp.self_of_nhds,frame_of_small (H:=H ∘ v) hs ?_ (ht.eventually hp) ?_⟩
  · exact (ht.eventually h).mono fun t hy hn => markedAt_iff.mpr ((markedAt_iff.mp (hy hn)).comp (hv t))
  exact (ht.eventually hc).mono fun t hy => hy.comp (hv t).continuousAt

end ZilberPink.Coordinates.HorizontalExtension
