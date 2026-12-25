import ZilberPink.ABYLocal
import ZilberPink.CMFilling
import ZilberPink.CMSubmersiveRank
import ZilberPink.ModelConjugation.Dominance
import ZilberPink.OrbitLoss.Defect
import ZilberPink.ProjectiveArc

/-!
# Special subvarieties through a submersive point

On the smooth locus of the member a period kernel embeds into the
ambient period kernel. Submersivity persists in the classical
topology, so the initial point may be singular on the member.
-/

namespace ZilberPink.Coordinates.Variation
open Set Filter Module ProjectiveModel
open private factor_plot derivative_eq kernel_rank_le from ZilberPink.ABYLocal
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X} {x : B.X}

theorem period_loss_of_submersion (hx : x ∈ (Y : Set B.X)) (hs : V.SubmersivePeriodAt x) :
    sdim Y - V.data.p Y ≤ sdim (whole B.X) - V.data.a (whole B.X) := by
  obtain ⟨D,hD,hn,hplot⟩ := B.M.generic_immersedPlot Y
  obtain ⟨u,_,_,hu⟩ := B.M.exists_arc_diff hD hn hx (V.near_submersivePeriodAt hs)
  let y := u 1
  obtain ⟨⟨d,A,F,hF,hr⟩,hy,hy'⟩ := hu 1 ⟨zero_lt_one,le_rfl⟩
  obtain ⟨T⟩ := hplot y hy hy'
  obtain ⟨g,hg,hga,hge⟩ := factor_plot A.toLocalPlot T.center T.plot (Eventually.of_forall fun _ => mem_univ _)
  have hj := A.chart.self_of_nhds
  rw [A.center] at hj
  let P := (fderiv ℂ g 0).toLinearMap
  have hP : Function.Injective P := by
    have he := derivative_eq hg (A.plot.analytic_chart A.chart.self_of_nhds) hga (hge.fun_comp (B.M.chart A.j))
    intro s t hst
    apply T.injective_chart hj
    change (fderiv ℂ (B.M.chart A.j ∘ T.g) 0).toLinearMap s = (fderiv ℂ (B.M.chart A.j ∘ T.g) 0).toLinearMap t
    rw [he]
    exact congrArg (fderiv ℂ (B.M.chart A.j ∘ A.g) 0) hst
  obtain ⟨m,R,ha,hR⟩ := V.exists_flag_coordinates B.smooth (V.covers y)
  let L := (fderiv ℂ (R ∘ A.g) 0).toLinearMap
  have he : finrank ℂ L.range = flagRank V.label F := hR.self.2 _ _ _ A.center A.plot hF
  have hi : T.g 0 ∈ V.patch y := T.center.symm ▸ V.covers y
  obtain ⟨K,hK⟩ := V.transversality y _ _ T.plot (T.plot.eventually_of_near (V.openPatch _ _ hi))
  have hA : B.M.GermAnalytic R (A.g 0) := A.center.symm ▸ ha
  have hk : (fderiv ℂ (R ∘ T.g) 0).toLinearMap = L.comp P :=
    derivative_eq hg (hA.plot A.plot) hga (hge.fun_comp R)
  have hp : (finrank ℂ (L.comp P).range : ℤ) ≤ V.data.p Y := by
    rw [←hk,hR.self.2 _ _ _ T.center T.plot hK]
    exact V.flagRank_le_period T.plot T.lands hi hK
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := (L.comp P).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h₁ h₂
  have hh := kernel_rank_le L P hP
  have hd := B.M.immersedPlot_dimension A
  unfold sdim
  omega

theorem saturated_at_submersion (hx : x ∈ (Y : Set B.X)) (hs : V.SubmersivePeriodAt x)
    (hy : Y ∈ V.data.special) : V.data.a Y ≤ V.data.p Y := by
  have h := V.period_loss_of_submersion hx hs
  have hc : sdim (whole B.X) - sdim Y ≤ V.data.a (whole B.X) - V.data.a Y :=
    (V.data_bounds B.smooth).codim_le hy (le_whole Y)
  omega

end
end ZilberPink.Coordinates.Variation

/-!
## Translating a flag into an open set of regular points

Density of rational translates and submersive recovery on the open
set put even a critical point on a correspondence dominating both
projections. No field of definition of the correspondence is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

section Translate

open ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)

local notation "G" => V.genericGroup x
local notation "O" => orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)

open private orbit_dense from ZilberPink.CMFilling

theorem exists_match_in_open {U : Set B.X} (hu : IsOpen U) (hn : U.Nonempty)
    (hs : ∀ x ∈ U, V.SubmersivePeriodAt x) :
    ∃ y ∈ U, ∃ Y : Subvariety (B.product B).X,
      ProjectiveModel.Product.mk x y ∈ (Y : Set (B.product B).X) ∧
      (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X) ∧
      (B.M.regular_fst B.M).imageClosure Y = whole B.X ∧
      (B.M.regular_snd B.M).imageClosure Y = whole B.X := by
  have hG := V.rational_genericGroup B.smooth x
  have hT := V.torus_subset_genericGroup x
  have hH := V.polarized x x (V.covers x)
  have hdense := orbit_dense V x (hG.mem_real_orbit_self (a:=V.label) hH.basis)
  have hh := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hh
  have hO : B.M.Near x fun y => V.H x y ∈ O :=
    (hh.and (V.near_real_orbit_of_subset B.smooth (V.covers x) hG (pointGroup_le _ _ _ hG hT))).mono
      fun y hu => hu.2 (hu.1 (mem_univ y)).2
  have hn' : ¬ (whole B.X : Set B.X) ⊆ Uᶜ := by
    obtain ⟨y,hy⟩ := hn
    exact fun h => h (mem_univ y) hy
  obtain ⟨v,_,_,hv⟩ := B.M.exists_arc_diff hu.isClosed_compl hn' (mem_univ x)
    ((V.openPatch x x (V.covers x)).and hO.near)
  let z := v 1
  obtain ⟨⟨hz,hz'⟩,_,hu'⟩ := hv 1 ⟨zero_lt_one,le_rfl⟩
  have hzu : z ∈ U := not_not.mp hu'
  obtain ⟨d,L,K,hK,hr⟩ := hs z hzu
  let P := L.toLocalPlot
  have hc : P.g 0 ∈ V.patch x := P.center.symm ▸ hz
  obtain ⟨F,hF⟩ := V.transversality x _ _ P.plot (P.plot.eventually_of_near (V.openPatch _ _ hc))
  have aF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hkc : P.g 0 ∈ V.patch z := P.center.symm ▸ V.covers z
  have hk : flagRank V.label K = flagRank V.label F :=
    flagRank_eq_of_flagKernel_eq hK.flags.self_of_nhds.1 hF.flags.self_of_nhds.1
      (V.chart_flagKernel P.plot hc hkc hK hF)
  have hgm : B.M.Near (P.g 0) (fun y => V.H x y ∈ O) := P.center.symm ▸ hz'
  have hA : ∀ᶠ t in 𝓝 0, F t ∈ O := (hF.flags.and (P.plot.eventually_of_near hgm)).mono
    fun _ u => mem_orbitFrames_of_step_eq u.1.1 u.1.2 u.2
  have ht := hG.regularAt_realOrbit_of_mem hH hT hA.self_of_nhds
  rw [←domain_eq_generic_rank V x] at ht
  obtain ⟨q,hq,hq₀,he⟩ := exists_orbitFlags_section ht aF hA (by omega)
  have hnear := (V.openPatch x _ hc).and ((B.M.near_of_isOpen hu (P.center.symm ▸ hzu)).and hgm.near)
  have hlim : Tendsto q (𝓝 (F 0)) (𝓝 0) := by simpa only [hq₀] using hq.continuousAt.tendsto
  have hf := hlim.eventually ((P.plot.eventually_of_near hnear).and hF.flags)
  obtain ⟨D,⟨hD,e,hE,hm⟩,he',⟨hy,hyu,hglob⟩,_,hflags⟩ :=
    ((mem_closure_iff_frequently.mp (hdense hA.self_of_nhds)).and_eventually (he.and hf)).exists
  have heq : ReturnLocus.Match V x e ⟨x,P.g (q D)⟩ :=
    fun p => (hm p).trans ((he' hD p).trans (hflags p))
  obtain ⟨Y,_,hY,hp,hf,hg⟩ := V.exists_dominant_match hy (hs _ hyu) hglob e
    (realIdentityGroup_subset hE) heq
  exact ⟨_,hyu,Y,hp,hY,hf,hg⟩

end Translate
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {x y : B.X} {Y : Subvariety (B.product B).X}

theorem point_ranks_of_dominant_match
    (hxy : (⟨x,y⟩ : (B.product B).X) ∈ (Y : Set (B.product B).X))
    (hr : (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X))
    (hf : (B.M.regular_fst B.M).imageClosure Y = whole B.X)
    (hg : (B.M.regular_snd B.M).imageClosure Y = whole B.X) :
    V.pointOrbitRank x = V.pointOrbitRank y := by
  let C := B.product B
  let a : C.X := ⟨x,y⟩
  let W : Variation C.M (r+r) := V.productSum V rfl
  let f : C.M.RegularInCharts B.M (fun t : C.X => t.fst) := B.M.regular_fst B.M
  let g : C.M.RegularInCharts B.M (fun t : C.X => t.snd) := B.M.regular_snd B.M
  let U := V.pullback f
  let T := V.pullback g
  have hu : W.LocalHodgeRepresentation U := (T.directSum_quotient_right U rfl).representation
  have ht : W.LocalHodgeRepresentation T := (T.directSum_quotient_left U rfl).representation
  have h₁ : U.data.a Y = V.data.a (whole B.X) :=
    (V.pullback_ranks f B.smooth Y).2.trans (congrArg _ hf)
  have h₂ : T.data.a Y = V.data.a (whole B.X) :=
    (V.pullback_ranks g B.smooth Y).2.trans (congrArg _ hg)
  have hz : point a ≤ Y := singleton_subset_iff.mpr hxy
  have hU := hu.increment C.smooth hz
  have hT := ht.increment C.smooth hz
  have kU := hu.orbit_le (point a)
  have kT := ht.orbit_le (point a)
  change W.data.a Y ≤ _ at hr
  have h : U.data.a (point a) = T.data.a (point a) := by omega
  rw [domain_point,domain_point] at h
  exact h

end
end ZilberPink.Coordinates.Variation

/-!
## Propagation from submersive points of orbit dimension zero

On the chosen open, a special member through a point is saturated.
A nearby point of orbit dimension zero on the member lets us bound
the stationary dimension of its conjugate. Dominant matches carry
the comparison from this open back to every critical point.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem invariant_of_submersive_zero {U : Set B.X} (hu : IsOpen U) (hn : U.Nonempty)
    (hs : ∀ x ∈ U, V.SubmersivePeriodAt x)
    (hm : V.restrictedMonodromyRank (whole B.X) = V.data.a (whole B.X))
    (hz : ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) x,
      V.SubmersivePeriodAt x → V.SubmersivePeriodAt (A.e x) →
      V.pointOrbitRank x = 0 → V.pointOrbitRank (A.e x) = 0) : DomainInvariant (B := B) V := by
  obtain ⟨S,hS⟩ := hz
  obtain ⟨T,hT⟩ := invariant_monodromy V
  obtain ⟨R,hR⟩ := parameters_square V hm
  obtain ⟨F,hF⟩ := parameters_closed B hu.isClosed_compl
  refine domainInvariant_of_points ⟨S ∪ T ∪ R ∪ F,fun σ hσ A x => ?_⟩
  have hopen (y : B.X) (hy : y ∈ U) : A.e y ∈ U := by
    by_contra h
    have hh : A.e y ∈ A.e '' Uᶜ := by rw [hF σ (hσ.mono Finset.subset_union_right) A]; exact h
    obtain ⟨v,hv,he⟩ := hh
    exact hv (A.e.injective he ▸ hy)
  have aux (y : B.X) (hy : y ∈ U) : V.pointOrbitRank (A.e y) ≤ V.pointOrbitRank y := by
    obtain ⟨Y,hY,hx,he⟩ := V.exists_special_above B.smooth.1 (point y)
    have hr := (V.domain_eq_smooth B.smooth hx he.symm).symm.trans (V.domain_point y)
    have hp := V.saturated_at_submersion (hx rfl) (hs y hy) hY
    have hd := V.closure_rank_zero hp
    have hn' : B.M.point y ∈ B.M.value ⁻¹' (Y : Set B.X) := hx rfl
    rw [←hd] at hn'
    have ho := (B.M.eventually_point_iff y (· ∈ U)).mpr (B.M.near_of_isOpen hu hy)
    obtain ⟨z,⟨hzY,hz'⟩,hzu⟩ := ((mem_closure_iff_frequently.mp hn').and_eventually ho).exists
    have hzero := hS σ (fun c hc => hσ c (by simp [hc])) A (B.M.value z)
      (hs _ hzu) (hs _ (hopen _ hzu)) hz'
    have hg : point (A.e (B.M.value z)) ≤ A.var Y := singleton_subset_iff.mpr ((A.mem Y _).mpr hzY)
    have ht := V.stationary_rank_antitone hg
    change V.data.a (A.var Y) - V.restrictedMonodromyRank (A.var Y) ≤
      V.data.a (point (A.e (B.M.value z))) - V.restrictedMonodromyRank (point (A.e (B.M.value z))) at ht
    rw [V.domain_point,hzero,
      V.restricted_rank_zero (V.period_point _),hT σ (fun c hc => hσ c (by simp [hc])) A Y] at ht
    have hl := V.domain_mono (A.var.monotone hx)
    rw [A.point,V.domain_point] at hl
    have hu := (V.restrictedMonodromyRank_bounds Y).2
    omega
  obtain ⟨D,hpair,hD⟩ := hR σ (fun c hc => hσ c (by simp [hc])) A
  obtain ⟨y,hy,Y,hxy,hr,hf,hg⟩ := V.exists_match_in_open x hu hn hs
  obtain ⟨hf',hg',hr'⟩ := hD Y hf hg
  have hxy' : Secants.pair B (A.e x) (A.e y) ∈ (D.var Y : Set (B.product B).X) := by
    rw [←hpair]
    exact (D.mem Y _).mpr hxy
  rw [V.point_ranks_of_dominant_match hxy hr hf hg,
    V.point_ranks_of_dominant_match hxy' (hr'.trans_le hr) hf' hg']
  exact aux y hy

end
end ZilberPink.Coordinates.ModelConjugation
