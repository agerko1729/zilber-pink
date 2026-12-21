import ZilberPink.CMMatchChart
import ZilberPink.CMMatchRank
import ZilberPink.GOOpenPaths

/-! Dominant special correspondences through rationally matching flags. -/

namespace ZilberPink.Coordinates.Variation

open Set Filter Function HodgeSum
open scoped Topology

noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {x u v : B.X} {e : RationalChange r}

private theorem MatchChart.fills (T : V.MatchChart x e u v) {J : B.X → Prop} (hJ : B.M.Near v J) :
    B.M.Near u (fun a => ∃ b, J b ∧ ReturnLocus.Match V x e ⟨a,b⟩) := by
  have h := T.C.plot.eventually_of_near (T.C.center.symm ▸ hJ)
  have hh : Tendsto T.f (𝓝 (0,0)) (𝓝 0) := by simpa only [T.center] using T.analytic.continuousAt.tendsto
  obtain ⟨U,hU,W,hW,hc⟩ := mem_nhds_prod_iff.mp (T.recovery.and (hh.eventually h))
  apply T.A.near_of_eventually
  filter_upwards [hU] with t ht
  have hk := hc (a := (t,0)) ⟨ht,mem_of_mem_nhds hW⟩
  exact ⟨_,hk.2,hk.1.1⟩

private theorem MatchChart.special_near (T : V.MatchChart x e u v) (hu : u ∈ V.patch x) (hv : v ∈ V.patch x) :
    ∃ Y : Subvariety (B.product B).X, Y ∈ (V.productSum V rfl).data.special ∧
      (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X) ∧
      ∃ J K : B.X → Prop, B.M.Near u J ∧ B.M.Near v K ∧
        ∀ a b, J a → K b → ReturnLocus.Match V x e ⟨a,b⟩ → ProjectiveModel.Product.mk a b ∈ (Y : Set (B.product B).X) := by
  let D := Vec (T.d+T.k)
  let split := fun w : D => (left w,right w)
  have hl : AnalyticAt ℂ (left : D → Vec T.d) 0 := Segre.analyticAt_restrict _ _
  have hr : AnalyticAt ℂ (right : D → Vec T.k) 0 := Segre.analyticAt_restrict _ _
  have hs : AnalyticAt ℂ split 0 := hl.prod hr
  let f := T.f ∘ split
  have hf : AnalyticAt ℂ f 0 := T.analytic.comp_of_eq hs rfl
  have hf₀ : f 0 = 0 := T.center
  let g : D → (B.product B).X := fun t => ⟨T.A.g (left t),T.C.g (f t)⟩
  have hg : (B.product B).M.Plot g := by
    obtain ⟨i,hi,hp⟩ := T.A.plot
    obtain ⟨j,hj,hq⟩ := T.C.plot
    have ha : Tendsto (left : D → Vec T.d) (𝓝 0) (𝓝 0) := hl.continuousAt
    have hb : Tendsto f (𝓝 0) (𝓝 0) := hf₀ ▸ hf.continuousAt.tendsto
    refine ⟨Segre.index i j,((ha.eventually hi).and (hb.eventually hj)).mono fun _ h =>
      (B.M.segre_nonzero_iff B.M).mpr h,?_⟩
    exact (Segre.analyticAt_tensor (hp.comp_of_eq hl rfl) (hq.comp_of_eq hf hf₀)).congr
      (.of_forall fun t => (B.M.segre_chart B.M (g t) i j).symm)
  have hg₀ : g 0 = ⟨u,v⟩ := ProjectiveModel.Product.ext T.A.center ((congrArg T.C.g hf₀).trans T.C.center)
  obtain ⟨Y,hY,hR,he⟩ := ReturnLocus.exists_special_of_match V x e hg
    (by rw [hg₀]; exact ⟨hv,hu⟩) ((hs.continuousAt.tendsto.eventually T.recovery).mono fun _ h => h.1)
  let j : Vec T.d × Vec T.k → D := fun w => Fin.append w.1 w.2
  have hj₀ : j (0,0) = 0 := ext_vec (left_append ..) (right_append ..)
  have ht : Tendsto j (𝓝 (0,0)) (𝓝 0) := hj₀ ▸ (show Continuous j from Fin.continuous_append _ _).tendsto _
  obtain ⟨U,hU,W,hW,hc⟩ := mem_nhds_prod_iff.mp (T.recovery.and (ht.eventually he))
  refine ⟨Y,hY,hR,(· ∈ T.A.g '' U),(· ∈ T.C.g '' W),
    T.A.near_of_eventually (Filter.Eventually.mono hU fun t h => ⟨t,h,rfl⟩),
    T.C.near_of_eventually (Filter.Eventually.mono hW fun t h => ⟨t,h,rfl⟩),?_⟩
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ h
  obtain ⟨hh,hm⟩ := hc (a := (a,b)) ⟨ha,hb⟩
  have hq : T.f (a,b) = b := hh.2 h
  simpa only [g,j,f,comp_apply,split,left_append,right_append,hq] using hm

private theorem match_reverse (h : ReturnLocus.Match V x e ⟨u,v⟩) :
    ReturnLocus.Match V x e.reverse ⟨v,u⟩ := by
  intro p
  change step V.label (e.v * V.H x v) p = step V.label (V.H x u) p
  have he : step V.label (e.l * V.H x u) p = step V.label (V.H x v) p := h p
  rw [step_mul_congr _ he.symm,←mul_assoc,e.vl,one_mul]

private theorem whole_of_near {Y : Subvariety B.X} (h : B.M.Near u (· ∈ (Y : Set B.X))) :
    Y = whole B.X := by
  refine le_antisymm (le_whole Y) fun a _ => ?_
  by_contra hn
  obtain ⟨_,h₁,h₂⟩ := B.M.exists_in_open_near Y.isClosed.isOpen_compl ⟨a,hn⟩ h
  exact h₁ h₂

private theorem submersive_near {J : B.X → Prop} (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X))
    (hJ : B.M.Near x J) : ∃ t, J t ∧ V.SubmersivePeriodAt t := by
  obtain ⟨u,hu,hsub⟩ := mem_closure_iff_nhds.mp (V.dense_submersivePeriodAt h (B.M.point x)) _
    ((B.M.eventually_point_iff x (J ∘ B.M.value)).mpr hJ)
  exact ⟨B.M.value u,hu,hsub⟩

variable (V) {y : B.X}

private theorem dominant_right (hy : y ∈ V.patch x) (hs : V.SubmersivePeriodAt y)
    (hO : B.M.Near x (fun t => V.H x t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)))
    (ho : B.M.Near y (fun t => V.H x t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)))
    (he : e.l ∈ V.genericGroup x) (T : V.MatchChart x e x y) (Y : Subvariety (B.product B).X)
    {J K : B.X → Prop} (hJ : B.M.Near x J) (hK : B.M.Near y K)
    (hmatch : ∀ a b, J a → K b → ReturnLocus.Match V x e ⟨a,b⟩ →
      ProjectiveModel.Product.mk a b ∈ (Y : Set (B.product B).X)) :
    (B.M.regular_snd B.M).imageClosure Y = whole B.X := by
  have hg := V.rational_genericGroup B.smooth x
  have hpa : V.data.a (whole B.X) ≤ V.data.p (whole B.X) := by
    obtain ⟨d,L,F,hF,hk⟩ := hs
    rw [←hk]
    exact V.flagRank_le_period L.plot L.lands (L.center.symm ▸ V.covers y) hF
  have hx := (hJ.near.and hO.near).and (V.openPatch x x (V.covers x))
  have hy' := (hK.near.and ho.near).and (V.openPatch x y hy)
  obtain ⟨t,⟨⟨⟨hJa,hOa⟩,ha⟩,b,⟨⟨hKb,hOb⟩,hb⟩,hab⟩,hs'⟩ := submersive_near hpa (hx.and (T.fills hy'))
  have he' : e.reverse.l ∈ V.genericGroup x := by
    change e.v ∈ _
    rw [←Matrix.inv_eq_right_inv e.lv]
    exact hg.inv_mem he
  obtain ⟨S⟩ := V.exists_matchChart x e.reverse he' hb ha hOb hOa hs' (match_reverse hab)
  apply whole_of_near (u := b)
  refine (hKb.and (S.fills hJa)).mono ?_
  rintro b' ⟨hb',a',ha',hab'⟩
  exact subset_closure ⟨_,hmatch a' b' ha' hb' (match_reverse (e:=e.reverse) hab'),rfl⟩

/-- The first point can be critical. Near it we switch to a submersive
point in the same matching chart and then apply recovery in reverse. -/
theorem exists_dominant_match (hy : y ∈ V.patch x) (hs : V.SubmersivePeriodAt y)
    (ho : B.M.Near y (fun t => V.H x t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)))
    (e : RationalChange r) (he : e.l ∈ V.genericGroup x) (hm : ReturnLocus.Match V x e ⟨x,y⟩) :
    ∃ Y : Subvariety (B.product B).X, Y ∈ (V.productSum V rfl).data.special ∧
      (V.productSum V rfl).data.a Y ≤ V.data.a (whole B.X) ∧
      ProjectiveModel.Product.mk x y ∈ (Y : Set (B.product B).X) ∧
      (B.M.regular_fst B.M).imageClosure Y = whole B.X ∧ (B.M.regular_snd B.M).imageClosure Y = whole B.X := by
  have hg := V.rational_genericGroup B.smooth x
  have hG := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hG
  have hO : B.M.Near x (fun t => V.H x t ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup x)) (V.H x x)) :=
    (hG.and (V.near_real_orbit_of_subset B.smooth (V.covers x) hg
      (pointGroup_le _ _ _ hg (V.torus_subset_genericGroup x)))).mono fun t h => h.2 (h.1 (mem_univ t)).2
  obtain ⟨T⟩ := V.exists_matchChart x e he (V.covers x) hy hO ho hs hm
  obtain ⟨Y,hY,hr,J,K,hJ,hK,hmatch⟩ := T.special_near (V.covers x) hy
  refine ⟨Y,hY,hr,hmatch x y hJ.self hK.self hm,?_,?_⟩
  · apply whole_of_near (u := x)
    refine (hJ.and (T.fills hK)).mono ?_
    rintro a ⟨ha,b,hb,hab⟩
    exact subset_closure ⟨_,hmatch a b ha hb hab,rfl⟩
  exact V.dominant_right hy hs hO ho he T Y hJ hK hmatch

end
end ZilberPink.Coordinates.Variation
