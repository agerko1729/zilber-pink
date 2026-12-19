import ZilberPink.AnalyticScalarImage

/-!
# Isolated points of a plane analytic germ

In a direction of finite order the solutions are selected
roots of a prepared polynomial. Off the central parameter
these roots have local analytic branches, so isolated
solutions cannot accumulate at the center.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Coordinates.Weierstrass RootElimination Filter Set
open scoped Topology

private theorem off_center {P : Vec 1 → Prop} (h : ∀ᶠ y in generic 0, P y) :
    ∀ᶠ y in 𝓝 (0 : Vec 1), y ≠ 0 → P y := by
  obtain ⟨f,hf,hn,hP⟩ := eventually_generic_iff.mp h
  let q : ℂ → Vec 1 := fun z _ => z
  have hq : AnalyticAt ℂ q 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hqt (t : Vec 1) : q (t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  have ht : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto _
  rcases (hf.comp_of_eq hq rfl).eventually_eq_zero_or_eventually_ne_zero with he | he
  · apply False.elim
    apply hn
    filter_upwards [ht.eventually he] with t h hn
    exact hn (by simpa only [Function.comp_apply,hqt] using h)
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp he),hP] with t he hP ht
  apply hP
  have h₀ : t 0 ≠ 0 := fun h => ht ((hqt t).symm.trans (congrArg q h))
  simpa only [Function.comp_apply,hqt] using he h₀

private theorem vertical_plane {S : Set (Vec 1 × ℂ)} (hs : ZerosAt S 0) (hv : Vertical S 0 0) :
    ∀ᶠ y in 𝓝 0, y ∈ S → y ≠ 0 → ∃ᶠ t in 𝓝 y, t ∈ S ∧ t ≠ y := by
  classical
  obtain ⟨I,hI,a,_⟩ := hv.zero_patch hs univ_mem
  letI := hI
  let Q := fun D : Set I => ∀ i, i ∈ D
  let L := fun y => rootSet Q (monicPoly (a.c y)) (fun i => lowerPoly (a.r i y))
  have h := generic_branches (Eventually.of_forall (fun y => monicPoly_degree (a.c y)))
    (fun i => Eventually.of_forall (fun y => natDegree_lowerPoly_le (a.r i y)))
    (analytic_monicPoly_coeff a.analytic) (fun i => analytic_lowerPoly_coeff (a.tests i)) Q
  have he : ∀ᶠ y in 𝓝 (0 : Vec 1), ∀ z, z ∈ L y ↔ (y,z) ∈ S ∧ z ∈ a.U := by
    simpa only [FiberPatch.roots,zero_add,Finset.image_id'] using a.mem_roots
  have h₁ : Tendsto Prod.fst (𝓝 (0 : Vec 1 × ℂ)) (𝓝 (0 : Vec 1)) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd (𝓝 (0 : Vec 1 × ℂ)) (𝓝 (0 : ℂ)) := continuous_snd.tendsto _
  filter_upwards [h₁.eventually (off_center h),h₁.eventually he.eventually_nhds,
    h₂.eventually hv.isolated,h₂.eventually a.near] with y hg he hz hm hy hn
  have hne : y.1 ≠ 0 := fun e => hn (Prod.ext e (hz (by simpa only [← e,Prod.mk.eta] using hy)))
  obtain ⟨g,hg,hg'⟩ := hg hne
  let w : L y.1 := ⟨y.2,(he.self_of_nhds _).mpr ⟨hy,hm⟩⟩
  have ht : Tendsto (fun t => (t,g w t)) (𝓝 y.1) (𝓝 y) := by
    simpa only [id_eq,(hg w).2,show w.val = y.2 from rfl,Prod.mk.eta] using
      (continuousAt_id.prodMk (hg w).1.continuousAt).tendsto
  intro no
  have ex : ∀ᶠ t in 𝓝[≠] y.1, False := by
    filter_upwards [self_mem_nhdsWithin,(ht.eventually no).filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds,hg'.filter_mono nhdsWithin_le_nhds] with t hn hno he hg
    have hm : g w t ∈ L t := by
      rw [show L t = _ from hg.2]
      exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
    exact hno ⟨((he _).mp hm).1,fun h => hn (congrArg Prod.fst h)⟩
  exact ex.exists.choose_spec

theorem ZerosAt.nonisolated_plane {S : Set (ℂ × ℂ)} {x : ℂ × ℂ} (hs : ZerosAt S x) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ≠ x → ∃ᶠ t in 𝓝 y, t ∈ S ∧ t ≠ y := by
  classical
  by_cases hm : S ∈ 𝓝 x
  · have h : ∀ᶠ y in 𝓝 x, y ∈ S := hm
    filter_upwards [h.eventually_nhds] with y hy _ _
    have hu : ∀ᶠ t in 𝓝[≠] y, t ∈ S ∧ t ≠ y :=
      (hy.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    exact hu.frequently.filter_mono nhdsWithin_le_nhds
  obtain ⟨F,hF,he⟩ := hs
  have hn : ∃ f ∈ F, ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
    by_contra! hh
    exact hm ((he.and ((eventually_all_finset F).mpr hh)).mono fun _ h => h.1.mpr h.2)
  obtain ⟨f,hf,hn⟩ := hn
  have hd : Module.finrank ℂ (Vec 2) = Module.finrank ℂ (ℂ × ℂ) := by simp
  let A := (LinearEquiv.ofFinrankEq _ _ hd).toContinuousLinearEquiv
  let u := A.symm x
  have h₀ : A u = x := A.apply_symm_apply x
  have ha := (hF f hf).comp_of_eq (A.toContinuousLinearMap.analyticAt u) h₀
  obtain ⟨r,hr,ha'⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  obtain ⟨y,hy,hy'⟩ := (hn.and_eventually ((A.symm.continuous.tendsto x).eventually
    (Metric.ball_mem_nhds u hr))).exists
  obtain ⟨e,he'⟩ := exists_finite_order_coordinates (d := 1) (f := f ∘ A)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ha' ⟨A.symm y,hy',by simpa using hy⟩
  let g := fun t => A (u + e t)
  let b := fun y => e.symm (A.symm y - u)
  have hg (t) : AnalyticAt ℂ g t := (A.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.add (e.toContinuousLinearMap.analyticAt _))
  have hgb (y) : g (b y) = y := by simp [g,b]
  have hbg (t) : b (g t) = t := by simp [g,b]
  have hg₀ : g 0 = x := by simp [g,h₀]
  have hbt : Tendsto b (𝓝 x) (𝓝 0) := by
    have hb : Continuous b := e.symm.continuous.comp (A.symm.continuous.sub continuous_const)
    simpa only [show b x = 0 by simp [b,u]] using hb.tendsto x
  have hS : ZerosAt (g ⁻¹' S) 0 := (show ZerosAt S x from ⟨F,hF,he⟩).preimage (hg 0) hg₀
  have hv : Vertical (g ⁻¹' S) 0 0 := by
    refine ⟨f ∘ g,(hF f hf).comp_of_eq (hg 0) hg₀,?_,?_⟩
    · simpa only [Function.comp_apply,zero_add,g] using (he' u (Metric.mem_ball_self hr)).ne
    have ht : Tendsto g (𝓝 0) (𝓝 x) := by simpa only [hg₀] using (hg 0).continuousAt.tendsto
    exact (ht.eventually he).mono fun _ h hy => h.mp hy f hf
  filter_upwards [hbt.eventually (vertical_plane hS hv)] with y hy hm hn
  have hne : b y ≠ 0 := fun h => hn ((hgb y).symm.trans ((congrArg g h).trans hg₀))
  have hh := hy (show g (b y) ∈ S by rwa [hgb]) hne
  have ht : Tendsto g (𝓝 (b y)) (𝓝 y) := by simpa only [hgb] using (hg (b y)).continuousAt.tendsto
  intro no
  apply hh
  filter_upwards [ht.eventually no] with t ht h
  exact ht ⟨h.1,fun he => h.2 ((hbg t).symm.trans (congrArg b he))⟩

end ZilberPink.ComplexGerms
