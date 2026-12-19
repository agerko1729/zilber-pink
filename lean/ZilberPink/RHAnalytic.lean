import ZilberPink.AnalyticBoundary
import ZilberPink.Base
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Several-variable analyticity by iterated Cauchy integration

Carry continuous boundary parameters through induction on the
number of variables. The last circle integral is a continuous
linear map for the supremum norm on the boundary functions.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Coordinates.Weierstrass Metric Filter
open scoped Topology

noncomputable section

private def integrateFamily {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {r : ℝ} (hr : 0 ≤ r) : C(K × Boundary r, ℂ) →L[ℂ] C(K, ℂ) where
  toFun f := (⟨cauchyIntegral hr, (cauchyIntegral hr).continuous⟩ : C(_, ℂ)).comp f.curry
  map_add' f g := by
    ext x
    exact map_add (cauchyIntegral hr) (f.curry x) (g.curry x)
  map_smul' c f := by
    ext x
    exact map_smul (cauchyIntegral hr) c (f.curry x)
  cont := (ContinuousMap.continuous_postcomp _).comp ContinuousMap.continuous_curry

private theorem analytic_family_zero {d : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : Vec d × K → ℂ} (h : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ y : K,
      ContinuousAt f (t, y) ∧ DifferentiableAt ℂ (fun s => f (s, y)) t) :
    ∃ F : Vec d → C(K, ℂ), AnalyticAt ℂ F 0 ∧ ∀ᶠ t in 𝓝 0, ∀ y, F t y = f (t, y) := by
  induction d generalizing K with
  | zero =>
    have hc : Continuous (fun y => f (0, y)) := continuous_iff_continuousAt.mpr
      fun y => (h.self_of_nhds y).1.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl
    refine ⟨fun _ => ⟨_, hc⟩, analyticAt_const, Eventually.of_forall fun t y => ?_⟩
    rw [Subsingleton.elim t 0]
    rfl
  | succ d ih =>
    have hd : Module.finrank ℂ (Vec d × ℂ) = Module.finrank ℂ (Vec (d+1)) := by simp [Vec]
    let e := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
    have h' : ∀ᶠ u in 𝓝 (0 : Vec d × ℂ), ∀ y : K,
        ContinuousAt f (e u, y) ∧ DifferentiableAt ℂ (fun s => f (s, y)) (e u) := by
      have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa using e.continuous.tendsto 0
      exact ht.eventually h
    obtain ⟨R, hR, hf⟩ := Metric.mem_nhds_iff.mp h'
    let r := R/2
    have hr : 0 < r := half_pos hR
    have hb (t : Vec d) (z : ℂ) (ht : ‖t‖ < r) (hz : ‖z‖ ≤ r) : (t,z) ∈ ball 0 R := by
      rw [mem_ball, dist_zero_right]
      exact (max_le ht.le hz).trans_lt (half_lt_self hR)
    let g := fun u : Vec d × (K × Boundary r) => f (e (u.1, u.2.2.val), u.2.1)
    have hg : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ y : K × Boundary r,
        ContinuousAt g (t, y) ∧ DifferentiableAt ℂ (fun s => g (s, y)) t := by
      filter_upwards [ball_mem_nhds 0 hr] with t ht y
      obtain ⟨hc, ha⟩ := hf (hb t y.2.val (by simpa using ht) (by simp)) y.1
      have hi : Continuous (fun u : Vec d × (K × Boundary r) => (e (u.1, u.2.2.val), u.2.1)) := by fun_prop
      have hj : Differentiable ℂ (fun s : Vec d => e (s, y.2.val)) := by fun_prop
      have ha' := ha.comp t (hj t)
      exact ⟨hc.comp_of_eq hi.continuousAt rfl, ha'⟩
    obtain ⟨H, ha, he⟩ := ih hg
    let D := fun z : ℂ => coordinate r - z • 1
    have hD : AnalyticAt ℂ D 0 := analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
    have hunit : IsUnit (D 0) := isUnit_coordinate_sub (by simpa using hr)
    let u := fun z => Ring.inverse (D z)
    have hu : AnalyticAt ℂ u 0 := (analyticOnNhd_inverse (D 0) hunit).comp hD
    let L := ContinuousMap.compCLM ℂ ℂ (⟨Prod.snd, continuous_snd⟩ : C(K × Boundary r, Boundary r))
    let A := integrateFamily (K := K) hr.le
    let F := fun t : Vec d × ℂ => A (H t.1 * L (u t.2))
    have hF : AnalyticAt ℂ F 0 := (A.analyticAt _).comp ((ha.comp_of_eq analyticAt_fst rfl).mul
      (((L.analyticAt _).comp hu).comp_of_eq analyticAt_snd rfl))
    have heq : ∀ᶠ t in 𝓝 (0 : Vec d × ℂ), ∀ y, F t y = f (e t, y) := by
      filter_upwards [ball_mem_nhds 0 hr, (continuous_fst.tendsto (0 : Vec d × ℂ)).eventually he] with t ht he y
      have ht' : ‖t‖ < r := by simpa using ht
      have hs := (norm_fst_le t).trans_lt ht'
      have hz := (norm_snd_le t).trans_lt ht'
      let v := fun z => f (e (t.1, z), y)
      have hv : DifferentiableOn ℂ v (closedBall 0 r) := by
        intro w hw
        have hh := (hf (hb t.1 w hs (by simpa using hw)) y).2
        have hp : Differentiable ℂ (fun z : ℂ => e (t.1, z)) := by fun_prop
        have hh' := hh.comp w (hp w)
        exact hh'.differentiableWithinAt
      exact (boundary_formula hr.le hv hz ((H t.1).curry y) (fun w => he (y, w))).symm
    have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto 0
    refine ⟨F ∘ e.symm, hF.comp_of_eq (e.symm.analyticAt _) (map_zero _), ?_⟩
    simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using ht.eventually heq

/-- Local complex differentiability in arbitrarily many variables
implies convergence of a power series at the center. -/
theorem analyticAt_of_eventually_differentiableAt {d : ℕ} {f : Vec d → ℂ} {x : Vec d}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : AnalyticAt ℂ f x := by
  let g := fun u : Vec d × Unit => f (x + u.1)
  have ht : Tendsto (x + ·) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (show Continuous (fun y : Vec d => x + y) by fun_prop).tendsto 0
  have hg : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ y : Unit,
      ContinuousAt g (t, y) ∧ DifferentiableAt ℂ (fun s => g (s, y)) t := by
    filter_upwards [ht.eventually h] with t hf y
    exact ⟨hf.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_fst) rfl,
      hf.comp t ((differentiableAt_const x).add differentiableAt_id)⟩
  obtain ⟨F, ha, he⟩ := analytic_family_zero hg
  have hx : AnalyticAt ℂ (fun y : Vec d => y - x) x := analyticAt_id.sub analyticAt_const
  have hp := ((ContinuousMap.evalCLM ℂ ()).analyticAt _).comp (ha.comp_of_eq hx (sub_self x))
  apply hp.congr
  have ht' : Tendsto (· - x) (𝓝 x) (𝓝 0) := by simpa only [sub_self] using hx.continuousAt.tendsto
  filter_upwards [ht'.eventually he] with y hy
  change F (y - x) () = f y
  simpa only [g, add_sub_cancel] using hy ()

end
end ZilberPink.ComplexGerms
