import ZilberPink.CMOrbitRecovery
import ZilberPink.CMSubmersiveRank
import ZilberPink.BKUHeckeClosed

/-! Local parametrization of all rational matches when the second period chart is submersive. -/

namespace ZilberPink.Coordinates.Variation

open Filter Set Function ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) (e : RationalChange r) {u v : B.X}

/-- The second parameter supplies the free directions along a period fiber.
A pair that already matches is left unchanged. -/
structure MatchChart (u v : B.X) where
  d : ℕ
  k : ℕ
  A : B.M.LocalPlot univ u d
  C : B.M.LocalPlot univ v k
  f : Vec d × Vec k → Vec k
  analytic : AnalyticAt ℂ f (0,0)
  center : f (0,0) = 0
  recovery : ∀ᶠ w in 𝓝 (0,0),
    ReturnLocus.Match V x e ⟨A.g w.1,C.g (f w)⟩ ∧ (ReturnLocus.Match V x e ⟨A.g w.1,C.g w.2⟩ → f w = w.2)

theorem exists_matchChart (he : e.l ∈ V.genericGroup x) (hu : u ∈ V.patch x) (hv : v ∈ V.patch x)
    (hU : B.M.Near u (fun y => V.H x y ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)))
    (hV : B.M.Near v (fun y => V.H x y ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)))
    (hs : V.SubmersivePeriodAt v) (hm : ReturnLocus.Match V x e ⟨u,v⟩) :
    Nonempty (V.MatchChart x e u v) := by
  let d := (Order.height (whole B.X)).toNat
  obtain ⟨A⟩ := B.smooth.2.exists_local_plot u
  obtain ⟨k,C,F,hF,hr⟩ := hs
  let O := orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)
  have hA : A.g 0 ∈ V.patch x := A.center.symm ▸ hu
  have hC : C.g 0 ∈ V.patch x := C.center.symm ▸ hv
  obtain ⟨D,hD⟩ := V.transversality x _ _ A.plot (A.plot.eventually_of_near (V.openPatch x _ hA))
  obtain ⟨S,hS⟩ := V.transversality x _ _ C.plot (C.plot.eventually_of_near (V.openPatch x _ hC))
  have hR := flagRank_eq_of_flagKernel_eq hS.flags.self_of_nhds.1 hF.flags.self_of_nhds.1
    (V.chart_flagKernel C.plot (C.center.symm ▸ V.covers v) hC hS hF)
  have hO : ∀ᶠ t in 𝓝 0, S t ∈ O := by
    filter_upwards [hS.flags,C.plot.eventually_of_near (C.center.symm ▸ hV)] with t h h'
    exact mem_orbitFrames_of_step_eq h.1 h.2 h'
  have hG := V.rational_genericGroup B.smooth x
  have hB := V.polarized x x (V.covers x)
  have hM : MapsTo e.act (V.genericGroup x) (V.genericGroup x) := by
    intro T hT
    have ht := hG.inv_mem he
    rw [Matrix.inv_eq_right_inv e.lv] at ht
    exact hG.mul_mem _ (hG.mul_mem _ he _ hT) _ ht
  have hd : (e.l * V.H x u).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero (V.polarized x u hu).basis
  have hmap := e.maps_real_orbit_of_meeting hG hG hM hB.basis hU.self
    (mem_orbitFrames_of_step_eq hd hm hV.self)
  let T := fun t => e.l * D t
  have ht : ∀ᶠ t in 𝓝 0, T t ∈ O := by
    filter_upwards [hD.flags,A.plot.eventually_of_near (A.center.symm ▸ hU)] with t h h'
    exact hmap (mem_orbitFrames_of_step_eq h.1 h.2 h')
  have h₀ (p) : step V.label (T 0) p = step V.label (S 0) p := by
    have h₁ := hD.flags.self_of_nhds.2 p
    have h₂ := hS.flags.self_of_nhds.2 p
    rw [comp_apply,A.center] at h₁
    rw [comp_apply,C.center] at h₂
    exact (step_mul_congr _ h₁).trans ((hm p).trans h₂.symm)
  have hreg := hG.regularAt_realOrbit_of_mem hB (V.torus_subset_genericGroup x) hO.self_of_nhds
  rw [←V.domain_eq_generic_rank x,←hr,←hR] at hreg
  have hSa : AnalyticAt ℂ S 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hS.analytic i)
  obtain ⟨q,hq,hq₀,hsolve⟩ := exists_orbitFlags_recovery hreg hSa hO le_rfl ht.self_of_nhds.1 h₀
  let W : Vec d × Vec k → Mat r × Vec k := fun w => (T w.1,w.2)
  have hTa : AnalyticAt ℂ T 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr (analytic_mul_frame (A := fun _ => e.l) (fun _ _ => analyticAt_const) hD.analytic i)
  have hW : AnalyticAt ℂ W (0,0) := (hTa.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  let f := q ∘ W
  have hf : AnalyticAt ℂ f (0,0) := hq.comp_of_eq hW rfl
  have hf₀ : f (0,0) = 0 := hq₀
  have hf' : Tendsto f (𝓝 (0,0)) (𝓝 0) := by simpa only [hf₀] using hf.continuousAt.tendsto
  refine ⟨⟨d,k,A,C.toLocalPlot,f,hf,hf₀,?_⟩⟩
  filter_upwards [hW.continuousAt.tendsto.eventually hsolve,
    (continuous_fst.tendsto ((0 : Vec d),(0 : Vec k))).eventually (ht.and hD.flags),
    (continuous_snd.tendsto ((0 : Vec d),(0 : Vec k))).eventually hS.flags, hf'.eventually hS.flags]
    with w hw h₁ h₂ h₃
  obtain ⟨h₄,h₅⟩ := hw h₁.1
  exact ⟨fun p => (step_mul_congr _ (h₁.2.2 p).symm).trans ((h₄ p).trans (h₃.2 p)),
    fun he' => h₅ fun p => (step_mul_congr _ (h₁.2.2 p)).trans ((he' p).trans (h₂.2 p).symm)⟩

end
end ZilberPink.Coordinates.Variation
