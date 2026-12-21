import ZilberPink.CMFilling
import ZilberPink.JointHodgeOrbit
import ZilberPink.PeriodModelComparison
import ZilberPink.StabilizerTransport

/-!
# From one generic fiber to local comparisons
-/

/-!
## Lifting arbitrary flag germs to full period models
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)
local notation "G" => V.genericGroup x
local notation "O" => orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)

/-- Arbitrary analytic flag germs in the marked domain can be
lifted to this full period model after one rational change. -/
theorem lift_flag_plot {d : ℕ} {D : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => D t i j) 0) (hD : ∀ᶠ t in 𝓝 0, D t ∈ O)
    (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    ∃ (e : RationalChange r) (f : Vec d → B.X), B.M.Plot f ∧
      ∀ᶠ t in 𝓝 0, f t ∈ V.patch x ∧ ∀ p, step V.label (e.l * D t) p = step V.label (V.H x (f t)) p := by
  obtain ⟨v,hv,hs,hV,e,he,hm⟩ := V.exists_submersive_translate x hD.self_of_nhds h
  obtain ⟨k,C,F,hF,hr⟩ := hs
  have hC : C.g 0 ∈ V.patch x := C.center.symm ▸ hv
  have hp := C.plot.eventually_of_near (V.openPatch x _ hC)
  obtain ⟨S,hS⟩ := V.transversality x _ _ C.plot hp
  have hR := flagRank_eq_of_flagKernel_eq hS.flags.self_of_nhds.1 hF.flags.self_of_nhds.1
    (V.chart_flagKernel C.plot (C.center.symm ▸ V.covers v) hC hS hF)
  have hO : ∀ᶠ t in 𝓝 0, S t ∈ O := by
    filter_upwards [hS.flags,C.plot.eventually_of_near (C.center.symm ▸ hV)] with t ht hu
    exact mem_orbitFrames_of_step_eq ht.1 ht.2 hu
  have hG := V.rational_genericGroup B.smooth x
  have hB := V.polarized x x (V.covers x)
  let T := fun t => e.l * D t
  have ht : ∀ᶠ t in 𝓝 0, T t ∈ O := by
    filter_upwards [hD] with t hu
    apply hG.mem_real_orbit_trans _ hu
    refine ⟨?_,e.l,he,fun _ => rfl⟩
    rw [show T t = e.l * D t from rfl,Matrix.det_mul]
    exact mul_ne_zero e.det_left_ne_zero hu.1
  have h₀ (p) : step V.label (T 0) p = step V.label (S 0) p := by
    have he' := hS.flags.self_of_nhds.2 p
    rw [comp_apply,C.center] at he'
    exact (hm p).trans he'.symm
  have hreg := hG.regularAt_realOrbit_of_mem hB (V.torus_subset_genericGroup x) hO.self_of_nhds
  rw [←V.domain_eq_generic_rank x,←hr,←hR] at hreg
  have hSa : AnalyticAt ℂ S 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hS.analytic i)
  obtain ⟨q,hq,hq₀,hsolve⟩ := exists_orbitFlags_recovery hreg hSa hO le_rfl ht.self_of_nhds.1 h₀
  let W := fun t => (T t,(0 : Vec k))
  have hTa : AnalyticAt ℂ T 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr (analytic_mul_frame (A:=fun _ => e.l) (fun _ _ => analyticAt_const) ha i)
  have hW : AnalyticAt ℂ W 0 := hTa.prod analyticAt_const
  let f := q ∘ W
  have hf : AnalyticAt ℂ f 0 := hq.comp_of_eq hW rfl
  have hf₀ : f 0 = 0 := hq₀
  have hf' : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf₀] using hf.continuousAt.tendsto
  have hfC : B.M.Plot (C.g ∘ f) := by
    obtain ⟨j,hj,hg⟩ := C.plot
    exact ⟨j,hf'.eventually hj,hg.comp_of_eq hf hf₀⟩
  refine ⟨e,C.g ∘ f,hfC,?_⟩
  filter_upwards [hW.continuousAt.tendsto.eventually hsolve,ht,hf'.eventually hp,hf'.eventually hS.flags]
    with t ht' hh hv' he'
  exact ⟨hv',fun p => ((ht' hh).1 p).trans (he'.2 p)⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Comparison at a single generic fiber

Only the first fiber must be generic. The comparison system must
fill its domain but may be matched at a critical or special point.
The two systems can have different ranks and Hodge numbers.
-/

namespace ZilberPink.Coordinates.WeightedVariation

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms HodgeSum
variable {A B : ModelObj} {w : ℤ} {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    {x : A.X} {y : B.X}
local notation "G" => pointGroup w V.V.label (V.V.H x x)
local notation "T" => pointGroup w W.V.label (W.V.H y y)

private theorem exists_transported_plot (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X))
    {d : ℕ} {f : Vec d → A.X} (hf : A.M.Plot f) :
    ∃ (e : RationalChange V.r) (F : Vec d → Mat V.r),
      (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧ ∀ᶠ t in 𝓝 0,
      F t ∈ orbitFrames V.V.label (realIdentityGroup G) (V.V.H x x) ∧
      f t ∈ V.V.patch (f 0) ∧ ∀ p, step V.V.label (e.l * V.V.H (f 0) (f t)) p = step V.V.label (F t) p := by
  let U := V.V
  let i := f 0
  have hg : U.genericGroup x = G := by
    rw [U.genericGroup_eq_of_max A.smooth (U.group_of_max_orbit_smooth A.smooth (mem_univ x) hm)]
    exact congrArg (fun a => pointGroup a U.label (U.H x x)) V.weight
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point i) (A.M.point x)
  let e := U.transportChange γ
  have hc := U.transportedFrame_mem_hodgeDomain A.smooth γ
  have hG := U.rational_genericGroup A.smooth i
  have hh := (U.exists_genericGroup_near A.smooth (U.openPatch i i (U.covers i))).1
  unfold Variation.GroupGerm at hh
  have hu := U.near_real_orbit_of_subset A.smooth (U.covers i) hG
    (pointGroup_le _ _ _ hG (U.torus_subset_genericGroup i))
  have hp := hf.eventually_of_near (U.openPatch i i (U.covers i))
  obtain ⟨L,hL⟩ := U.transversality i _ _ hf hp
  refine ⟨e,fun t => e.l * L t,analytic_mul_frame (A:=fun _ => e.l) (fun _ _ => analyticAt_const) hL.analytic,?_⟩
  filter_upwards [hp,hL.flags,hf.eventually_of_near (hh.and hu)] with t ht hf' h
  refine ⟨?_,ht,fun p => step_mul_congr e.l (hf'.2 p).symm⟩
  rw [←hg]
  apply (U.rational_genericGroup A.smooth x).mem_real_orbit_trans _ hc
  exact e.mem_real_orbit_mul (U.transport_maps_genericGroup γ)
    (mem_orbitFrames_of_step_eq hf'.1 hf'.2 (h.2 (h.1 (mem_univ _)).2))

/-- Lift the transported plot through the joint orbit and then,
after rational translation, through the second period map. -/
theorem OrbitMatch.plots (h : V.OrbitMatch W x y)
    (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X))
    (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) : V.PlotMatch W := by
  have hA : Polarized w V.V.label (V.V.Q x) (V.V.H x x) := by
    simpa only [V.weight] using V.V.polarized _ _ (V.V.covers x)
  have hB : Polarized w W.V.label (W.V.Q y) (W.V.H y y) := by
    simpa only [W.weight] using W.V.polarized _ _ (W.V.covers y)
  intro _ d f hf _
  obtain ⟨e,F,ha,hF⟩ := exists_transported_plot hm hf
  have ho := hF.mono fun _ ht => ht.1
  obtain ⟨_,R,hR,h₀⟩ := ho.self_of_nhds
  obtain ⟨S,_,hRS⟩ := exists_joint_real hA hB hR
  obtain ⟨D,hD,_,hs⟩ := lift_joint_plot hA hB ha ho hRS h₀
  have hsub : T ⊆ W.V.genericGroup y :=
    pointGroup_le _ _ _ (W.V.rational_genericGroup B.smooth y) (by simpa only [W.weight] using W.V.torus_subset_genericGroup y)
  have hk : ∀ᶠ t in 𝓝 0, D t ∈ orbitFrames W.V.label (realIdentityGroup (W.V.genericGroup y)) (W.V.H y y) := by
    filter_upwards [hs] with t hh
    obtain ⟨hd,P,Q,hPQ,_,hQ⟩ := hh
    exact ⟨hd,Q,realIdentityGroup_mono hsub (joint_real_mem hA hB hPQ).2,hQ⟩
  obtain ⟨k,g,hg,he⟩ := W.V.lift_flag_plot y hD hk hW
  refine ⟨g,hg,?_⟩
  filter_upwards [hF,hs,he] with t hi hh hj
  obtain ⟨_,P,Q,hPQ,hP,hQ⟩ := hh
  refine h.of_joint_translate hi.2.1 hj.1 hPQ e k.reverse (fun p => (hi.2.2 p).trans (hP p)) ?_
  intro p
  refine (step_mul_congr k.v (hj.2 p).symm).trans ?_
  rw [←mul_assoc,k.vl,one_mul]
  exact hQ p

/-- A generic fiber comparison is both necessary and sufficient.
The criterion does not refer to an arithmetic base. -/
theorem plotMatch_iff_generic (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) :
    V.PlotMatch W ↔ ∃ (x : A.X) (y : B.X), V.V.pointOrbitRank x = V.V.data.a (whole A.X) ∧
      V.OrbitMatch W x y := by
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := (V.V.domain_isGreatest (whole A.X)).1
    obtain ⟨v,hv⟩ := h.points z
    exact ⟨z,v,hz,hv⟩
  rintro ⟨z,v,hz,hv⟩
  exact hv.plots hz hW

/-- On stable models the covering hypothesis has a test at one point. -/
theorem OrbitMatch.arithmeticSpecials (h : V.OrbitMatch W x y)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hV : V.V.OrbitFromMonodromy) (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X))
    (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) :
    V.V.ArithmeticSpecials :=
  (h.plots hm hW).arithmeticSpecials ha hb hV (W.V.arithmetic_specials_of_filling hb hW)

theorem OrbitMatch.finiteOptima (h : V.OrbitMatch W x y) (hm : V.V.pointOrbitRank x = V.V.data.a (whole A.X))
    (hW : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) (hf : W.V.FiniteOptima) : V.V.FiniteOptima :=
  V.finiteOptima_of_matches W hf (h.plots hm hW).points

/-- Numerical characterization of having a stable comparison source. -/
theorem matchedSource_iff_generic :
    MatchedSource (A:=A) V ↔ ∃ (C : ModelObj) (_ : C.M.StableOverAlgebraics)
      (U : WeightedVariation C.M w) (a : A.X) (b : C.X),
      U.V.data.a (whole C.X) ≤ U.V.data.p (whole C.X) ∧
      V.V.pointOrbitRank a = V.V.data.a (whole A.X) ∧ V.OrbitMatch U a b := by
  constructor
  · rintro ⟨D,_,W,⟨C,hc,U,f,hf,hU,_,hr⟩,h⟩
    obtain ⟨a,_,ha⟩ := (V.V.domain_isGreatest (whole A.X)).1
    obtain ⟨v,hv⟩ := h.points a
    have he : W.PlotMatch U := .of_pullback hf hr
    obtain ⟨b,hb⟩ := he.points v
    exact ⟨C,hc,U,a,b,hU,ha,hv.trans hb⟩
  rintro ⟨C,hc,U,a,b,hU,ha,h⟩
  exact ⟨C,hc,U,.self hc hU,h.plots ha hU⟩

end
end ZilberPink.Coordinates.WeightedVariation
