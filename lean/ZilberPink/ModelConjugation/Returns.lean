import ZilberPink.BKUTorusReturn
import ZilberPink.CMDominantMatch

/-!
# A rational rotation detecting all moving directions

The split torus separates distinct Hodge indices. Injectivity of the
projected commutator on a given space of velocities is a determinantal
open condition, so at rank zero a rational element suffices.
-/

namespace ZilberPink.Coordinates

open Function GradeProjection
open private linear_test from ZilberPink.MLSpan
noncomputable section
variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

private theorem split_detects (hb : B.det ≠ 0) (X : Mat r)
    (h : lowerCoordinates a B (bracket (splitOperator w a B 2 1) X) = 0) :
    lowerCoordinates a B X = 0 := by
  let D := Matrix.diagonal (fun j => (2 : ℂ) ^ a j)
  let Y := B⁻¹ * X * B
  have hu := isUnit_iff_ne_zero.mpr hb
  have he : B⁻¹ * bracket (splitOperator w a B 2 1) X * B = D * Y - Y * D := by
    rw [show splitOperator w a B 2 1 = B * D * B⁻¹ by simp [splitOperator,D]]
    change B⁻¹ * (B * D * B⁻¹ * X - X * (B * D * B⁻¹)) * B = _
    simp only [mul_sub,sub_mul,mul_assoc,B.nonsing_inv_mul hu,mul_one,
      B.nonsing_inv_mul_cancel_left _ hu,Y]
  funext ij
  obtain ⟨⟨i,j⟩,hij⟩ := ij
  have hz := congrFun h ⟨(i,j),hij⟩
  change (B⁻¹ * bracket (splitOperator w a B 2 1) X * B) i j = 0 at hz
  simp only [he,Matrix.sub_apply,D,Matrix.diagonal_mul,Matrix.mul_diagonal,sub_eq_zero] at hz
  change Y i j = 0
  by_contra hn
  have hc : (2 : ℂ) ^ a i = 2 ^ a j := mul_right_cancel₀ hn (hz.trans (mul_comm _ _))
  have hr : (2 : ℝ) ^ a i = 2 ^ a j := by
    apply Complex.ofReal_injective
    simpa using hc
  exact ((zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)) (Finset.mem_filter.mp hij).2).ne hr

private theorem regular_linear (L : Mat r →ₗ[ℂ] ℂ) : FrameRegular L := by
  obtain ⟨p,hp⟩ := linear_test L
  exact ⟨p,1,fun T _ => by simpa [MatrixWords.eval] using (hp T).symm⟩

theorem Polarized.exists_transverse_rotation {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)
    (D : Vec d →ₗ[ℂ] Mat r) (hi : Injective ((lowerCoordinates a B).comp D)) :
    ∃ e : RationalChange r, e.l ∈ pointGroup w a B ∧
      ∀ v, lowerCoordinates a B (bracket e.l (D v)) = 0 → v = 0 := by
  let H := lowerCoordinates a B
  let K (U : Mat r) := H.comp ((bracket U).comp D)
  let T := splitOperator w a B 2 1
  have hk : (K T).ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun v hv =>
    hi ((split_detects hB.basis (D v) hv).trans (map_zero (H.comp D)).symm)
  obtain ⟨L,hL⟩ := (K T).exists_leftInverse_of_injective hk
  let A (U : Mat r) := LinearMap.toMatrix' (L.comp (K U))
  have hA : FrameRegular (fun U => (A U).det) := by
    apply FrameRegular.det
    intro i j
    let X := D (Pi.single j 1)
    let f := (LinearMap.proj i).comp (L.comp (H.comp (-bracket X)))
    have he : (fun U => A U i j) = f := by
      funext U
      rw [show A U = LinearMap.toMatrix' (L.comp (K U)) from rfl,LinearMap.toMatrix'_apply]
      change L (H (U * X - X * U)) i = L (H (-(X * U - U * X))) i
      rw [neg_sub]
    rw [he]
    exact regular_linear f
  have ht : (A T).det ≠ 0 := by simp [A,hL]
  obtain ⟨U,hU,hu⟩ : ∃ U ∈ RankZeroTorus.rationalCentral w a B, (A U).det ≠ 0 := by
    by_contra! hn
    exact ht (hA.zero_of_mem_closure (fun _ h => (rational_pointGroup w a B hB.basis).det_ne h.1) hn
      (RankZeroTorus.split_mem_closure hB h₀ (by norm_num) one_ne_zero))
  obtain ⟨hm,_,e,rfl⟩ := hU
  refine ⟨e,hm,fun v hv => ?_⟩
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu'
  change K e.l v = 0 at hv
  simp only [A,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,hv,map_zero]

end
end ZilberPink.Coordinates

/-!
## Transverse returns for a submersive period map

Choose a source slice complementary to the kernel of the period
differential. The second projection takes values in this slice.
Any fixed velocity must therefore lie in the slice, where the
rational rotation detects all directions. The containing algebraic
correspondence has both projections dominant.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Function Module GradeProjection
open scoped Topology Matrix.Norms.Elementwise
open private MatchChart.special_near dominant_right from ZilberPink.CMDominantMatch
open private whole_of_immersed from ZilberPink.CMReturnGraph
noncomputable section
variable {r d : ℕ} {a : Fin r → ℤ} {F : Vec d → Mat r}

private theorem fixed_velocity {F : Vec d → Mat r} {e : Mat r} {a : Fin r → ℤ}
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hb : (F 0).det ≠ 0)
    {h : Vec d → Vec d} (hh : AnalyticAt ℂ h 0) (h₀ : h 0 = 0)
    (hm : ∀ᶠ t in 𝓝 0, ∀ p, step a (e * F t) p = step a (F (h t)) p)
    {v : Vec d} (hv : fderiv ℂ h 0 v = v) :
    lowerCoordinates a (F 0) (bracket e (frameDerivative F v)) = 0 := by
  let A := F ∘ h
  let E := fun t => e * F t
  let C := fun t => (A t)⁻¹ * E t
  have hA : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0 := fun i j => (hF i j).comp_of_eq hh h₀
  have hA₀ : A 0 = F 0 := congrArg F h₀
  have ha : (A 0).det ≠ 0 := hA₀.symm ▸ hb
  have hE := analytic_mul_frame (A := fun _ => e) (fun _ _ => analyticAt_const) hF
  have hC := analytic_mul_frame (analytic_inverse_frame hA ha) hE
  have hu : ∀ᶠ t in 𝓝 0, IsUnit (A t).det :=
    ((analytic_det_frame hA).continuousAt.eventually_ne ha).mono fun _ ht => isUnit_iff_ne_zero.mpr ht
  have he : E =ᶠ[𝓝 0] fun t => A t * C t :=
    hu.mono fun t ht => ((A t).mul_nonsing_inv_cancel_left (E t) ht).symm
  have ht := tangent_congr_frame he v
  have he' : tangent E v = e * tangent F v := by
    rw [tangent_mul_frame (A := fun _ => e) (fun _ _ => analyticAt_const) hF v]
    have hz : tangent (fun _ : Vec d => e) v = 0 := by ext i j; simp [tangent]
    rw [hz,zero_mul,add_zero]
  rw [he',tangent_mul_frame (B := C) hA hC,hA₀,tangent_comp_analytic hF hh h₀,hv] at ht
  have hd := isUnit_iff_ne_zero.mpr hb
  have hc : C 0 = (F 0)⁻¹ * (e * F 0) := by unfold C E; rw [hA₀]
  have hT : (F 0)⁻¹ * bracket e (frameDerivative F v) * F 0 = tangent C v := by
    change (F 0)⁻¹ * (e * (tangent F v * (F 0)⁻¹) - tangent F v * (F 0)⁻¹ * e) * F 0 = _
    rw [mul_assoc,sub_mul]
    simp only [mul_assoc,(F 0).nonsing_inv_mul hd,mul_one,←hc,ht,add_sub_cancel_right,
      (F 0).nonsing_inv_mul_cancel_left _ hd]
  funext ij
  obtain ⟨⟨i,j⟩,hij⟩ := ij
  change ((F 0)⁻¹ * bracket e (frameDerivative F v) * F 0) i j = 0
  have hz : (fun t => C t i j) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [hu,hm] with t ht hm'
    exact (mem_step_iff a (A t) ht _ _).mp ((hm' _).subset (column_mem_step a (E t) j)) i
      (Finset.mem_filter.mp hij).2.not_ge
  rw [hT,tangent,hz.fderiv_eq]
  simp

private theorem exists_slice (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (h₀ : (F 0).det ≠ 0) :
    ∃ S : Vec (flagRank a F) →L[ℂ] Vec d, flagRank a (F ∘ S) = flagRank a F ∧
      Injective ((lowerCoordinates a (F 0)).comp ((frameDerivative F).comp S.toLinearMap)) := by
  let D := flagDerivative a F
  obtain ⟨s,hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let e := (finBasis ℂ D.range).equivFun.symm
  let S : Vec (flagRank a F) →L[ℂ] Vec d := (s.comp e.toLinearMap).toContinuousLinearMap
  have hi : Injective (D.comp S.toLinearMap) := by
    intro v w hv
    have h : (D.rangeRestrict.comp s) (e v) = (D.rangeRestrict.comp s) (e w) := Subtype.ext hv
    rw [hs] at h
    exact e.injective h
  refine ⟨S,?_,?_⟩
  · have hj : Injective (flagDerivative a (F ∘ S)) := by
      have he : flagDerivative a (F ∘ S) = D.comp S.toLinearMap := by
        apply LinearMap.ext
        intro v
        funext ij
        change (((F ∘ S) 0)⁻¹ * tangent (F ∘ S) v) _ _ = ((F 0)⁻¹ * tangent F _) _ _
        rw [comp_apply,map_zero,tangent_comp_linear S hF]
        rfl
      rwa [he]
    exact (LinearMap.finrank_range_of_inj hj).trans (by rw [finrank_pi,Fintype.card_fin])
  rw [←LinearMap.comp_assoc,show (lowerCoordinates a (F 0)).comp (frameDerivative F) = D
    from LinearMap.ext (lowerCoordinates_tangent h₀)]
  exact hi

variable {B : ModelObj} (V : Variation B.M r) {x : B.X}

private theorem submersive_return_chart (L : B.M.ImmersedPlot (whole B.X) x d)
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : (flagRank V.label F : ℤ) = V.data.a (whole B.X))
    (hx : V.pointOrbitRank x = 0)
    (ho : B.M.Near x (fun y => V.H x y ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x))) :
    ∃ (e : RationalChange r) (h : Vec d → Vec d), e.l ∈ V.genericGroup x ∧
      AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ (∀ v, fderiv ℂ h 0 v = v → v = 0) ∧
      ∀ᶠ t in 𝓝 0, ReturnLocus.Match V x e ⟨L.g t,L.g (h t)⟩ := by
  let G := V.genericGroup x
  let O := orbitFrames V.label (realIdentityGroup G) (V.H x x)
  have hb := V.polarized x x (V.covers x)
  have hG := V.rational_genericGroup B.smooth x
  have hT := V.torus_subset_genericGroup x
  obtain ⟨E,hE₀,hE,hker⟩ := hF.normalized (by simpa only [comp_apply,L.center] using hb.basis)
  rw [comp_apply,L.center] at hE₀
  have hd := hE.flags.self_of_nhds.1
  have hR := flagRank_eq_of_flagKernel_eq hd hF.flags.self_of_nhds.1 hker
  let k := flagRank V.label E
  obtain ⟨S,hS,hi⟩ := exists_slice (a:=V.label) hE.analytic hd
  rw [hE₀] at hi
  obtain ⟨e,he,hv⟩ := hb.exists_transverse_rotation hx _ hi
  have he' := pointGroup_le _ _ _ hG hT he
  have hfix := hb.step_eq_of_rank_zero hx he
  have hM : MapsTo e.act G G := by
    intro T h
    have ht := hG.inv_mem he'
    rw [Matrix.inv_eq_right_inv e.lv] at ht
    exact hG.mul_mem _ (hG.mul_mem _ he' _ h) _ ht
  have hO : ∀ᶠ t in 𝓝 0, E t ∈ O := by
    filter_upwards [hE.flags,L.plot.eventually_of_near (L.center.symm ▸ ho)] with t h h'
    rw [L.center] at h'
    exact mem_orbitFrames_of_step_eq h.1 h.2 h'
  let T := fun t => e.l * E t
  have ht : AnalyticAt ℂ T 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr (analytic_mul_frame (A:=fun _ => e.l) (fun _ _ => analyticAt_const) hE.analytic i)
  have hd' : (T 0).det ≠ 0 := by unfold T; rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hd
  have h₀ : ∀ p, step V.label (T 0) p = step V.label (E 0) p := by simpa [T,hE₀] using hfix
  have hmap := e.maps_real_orbit_of_meeting hG hG hM hb.basis hO.self_of_nhds
    (mem_orbitFrames_of_step_eq hd' h₀ hO.self_of_nhds)
  have hc : AnalyticAt ℂ (E ∘ S) 0 := (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hE.analytic i)
    : AnalyticAt ℂ E 0).comp_of_eq (S.analyticAt 0) S.map_zero
  have hm : ∀ᶠ t in 𝓝 0, (E ∘ S) t ∈ O := by
    exact (show Tendsto S (𝓝 0) (𝓝 0) by simpa using S.continuous.tendsto 0).eventually hO
  have hreg := hG.regularAt_realOrbit_of_mem hb hT hm.self_of_nhds
  rw [←V.domain_eq_generic_rank x,←hr,←hR] at hreg
  obtain ⟨q,hq,hq₀,hsolve⟩ := exists_orbitFlags_recovery hreg hc hm hS.ge hd' (by simpa using h₀)
  let A := fun t => (T t,(0 : Vec k))
  have hA : AnalyticAt ℂ A 0 := ht.prod analyticAt_const
  let f := q ∘ A
  have hf : AnalyticAt ℂ f 0 := hq.comp_of_eq hA rfl
  let h := S ∘ f
  have hh : AnalyticAt ℂ h 0 := (S.analyticAt _).comp hf
  have hz : h 0 = 0 := (congrArg S hq₀).trans S.map_zero
  have hstep : ∀ᶠ t in 𝓝 0, ∀ p, step V.label (e.l * E t) p = step V.label (E (h t)) p := by
    filter_upwards [hA.continuousAt.tendsto.eventually hsolve,hO] with t hs h'
    exact (hs (hmap h')).1
  refine ⟨e,h,he',hh,hz,?_,?_⟩
  · intro v heq
    have hzero := fixed_velocity hE.analytic hd hh hz hstep heq
    have hder : fderiv ℂ h 0 v = S (fderiv ℂ f 0 v) :=
      DFunLike.congr_fun (S.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv v
    rw [hE₀,←heq,hder] at hzero
    rw [←heq,hder,hv _ hzero,map_zero]
  have hlim : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [hz] using hh.continuousAt.tendsto
  filter_upwards [hE.flags,hstep,hlim.eventually hE.flags] with t h₁ h₂ h₃ p
  exact (step_mul_congr e.l (h₁.2 p).symm).trans ((h₂ p).trans (h₃.2 p))

open ProjectiveModel Segre

/-- At a rank-zero submersive point the first projection of the
germ fills the source. Both projections of its containing special
correspondence are dominant. -/
theorem exists_submersive_return (hf : V.SubmersivePeriodAt x) (hx : V.pointOrbitRank x = 0)
    (hd : sdim (whole B.X) = (d : ℤ)) :
    ∃ (Y : Subvariety (B.product B).X) (j : Fin B.n) (g : Vec d → (B.product B).X),
      (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X) ∧
      (B.M.regular_fst B.M).imageClosure Y = whole B.X ∧
      (B.M.regular_snd B.M).imageClosure Y = whole B.X ∧
      B.M.rep x j ≠ 0 ∧ g 0 = ⟨x,x⟩ ∧ (B.product B).M.Plot g ∧
      (∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (B.product B).X)) ∧
      Injective (fderiv ℂ (fun t => B.M.chart j (g t).fst - B.M.chart j (g t).snd) 0) := by
  have hf' := hf
  obtain ⟨k,L,F,hF,hk⟩ := hf'
  have hdim : sdim (whole B.X) = (k : ℤ) :=
    congrArg (fun n : ℕ => (n : ℤ)) (B.M.immersedPlot_dimension L).symm
  have : k = d := by omega
  subst k
  have hg := V.rational_genericGroup B.smooth x
  have hG := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hG
  have ho : B.M.Near x (fun t => V.H x t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)) :=
    (hG.and (V.near_real_orbit_of_subset B.smooth (V.covers x) hg
      (pointGroup_le _ _ _ hg (V.torus_subset_genericGroup x)))).mono fun t h => h.2 (h.1 (mem_univ t)).2
  obtain ⟨e,h,he,hh,h₀,hn,hm⟩ := submersive_return_chart V L hF hk hx ho
  have hm₀ : ReturnLocus.Match V x e ⟨x,x⟩ := by simpa only [h₀,L.center] using hm.self_of_nhds
  obtain ⟨A⟩ := V.exists_matchChart x e he (V.covers x) (V.covers x) ho ho hf hm₀
  obtain ⟨Y,_,hy,J,K,hJ,hK,hmatch⟩ := MatchChart.special_near A (V.covers x) (V.covers x)
  have hs := dominant_right V (V.covers x) hf ho ho he A Y hJ hK hmatch
  let g : Vec d → (B.product B).X := fun t => ⟨L.g t,L.g (h t)⟩
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [h₀] using hh.continuousAt.tendsto
  have hl : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set (B.product B).X) := by
    filter_upwards [L.plot.eventually_of_near (L.center.symm ▸ hJ),
      ht.eventually (L.plot.eventually_of_near (L.center.symm ▸ hK)),hm] with t ha hb hc
    exact hmatch _ _ ha hb hc
  have hj : B.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  let T := B.M.chart L.j ∘ L.g
  have hT : AnalyticAt ℂ T 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hR := hT.comp_of_eq hh h₀
  refine ⟨Y,L.j,g,hy,?_,hs,hj,by simp only [g,h₀,L.center],?_,hl,?_⟩
  · apply whole_of_immersed L.plot L.chart.self_of_nhds L.immersed hd
    exact hl.mono fun _ hz => subset_closure ⟨_,hz,rfl⟩
  · refine ⟨index L.j L.j,(L.chart.and (ht.eventually L.chart)).mono fun _ h' =>
      (B.M.segre_nonzero_iff B.M).mpr h',?_⟩
    exact (analyticAt_tensor hT hR).congr (.of_forall fun t => (B.M.segre_chart B.M (g t) L.j L.j).symm)
  change Injective (fderiv ℂ (T - T ∘ h) 0)
  have hT' : DifferentiableAt ℂ T (h 0) := by rw [h₀]; exact hT.differentiableAt
  rw [fderiv_sub hT.differentiableAt hR.differentiableAt,fderiv_comp _ hT' hh.differentiableAt,h₀]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  exact hn v (L.immersed (sub_eq_zero.mp hv).symm)

end
end ZilberPink.Coordinates.Variation
