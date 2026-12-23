import ZilberPink.FlagJets.Encode
import ZilberPink.BKUAnchorSpreadOpen
import ZilberPink.BKUCrossLine

/-!
# Algebraic curves through prescribed points

On a smooth base take coordinate parameters centered at the given point.
Lift a polynomial arc in these parameters, retaining the parameter itself
in a product with the affine line. The lifted germ lies on a curve that
is smooth at its center even when the projected arc is ramified there.
-/

namespace ZilberPink.Coordinates.FlagJets

open Function Filter Set ProjectiveModel
open scoped Topology
noncomputable section

/-- A local plot with a translated coordinate projection as inverse. -/
structure CoordinatePlot (B : ModelObj) (x : B.X) (d : ℕ) extends B.M.LocalPlot univ x d where
  idx : Fin d → Fin B.n
  projection : ∀ v, q v = v ∘ idx - B.M.chart j x ∘ idx
  parameters : ∀ᶠ t in 𝓝 0, q (B.M.chart j (g t)) = t

theorem exists_coordinatePlot (B : ModelObj) (x : B.X) :
    Nonempty (CoordinatePlot B x (Order.height (whole B.X)).toNat) := by
  classical
  obtain ⟨j, hj, i, s, hs, hsect, hnear⟩ := B.smooth.2 x
  let u := B.M.chart j x ∘ i
  let q := fun v : Vec B.n => v ∘ i - u
  let g := fun t => if h : ∃ y, B.M.rep y j ≠ 0 ∧ B.M.chart j y = s (t+u)
    then h.choose else x
  have hg (t) (h : ∃ y, B.M.rep y j ≠ 0 ∧ B.M.chart j y = s (t+u)) :
      B.M.rep (g t) j ≠ 0 ∧ B.M.chart j (g t) = s (t+u) := by
    simpa only [g, dif_pos h] using h.choose_spec
  have hr : B.M.Near x (fun y => B.M.rep y j ≠ 0 ∧ g (q (B.M.chart j y)) = y) := by
    refine hnear.mono fun y hy => ?_
    have he : B.M.chart j y = s (q (B.M.chart j y) + u) := by
      simpa only [q, sub_add_cancel] using hy.2.symm
    have hm := hg _ ⟨y, hy.1, he⟩
    exact ⟨hy.1, eq_of_chart_eq hm.1 hy.1 (hm.2.trans he.symm)⟩
  have hq : AnalyticAt ℂ q (B.M.chart j x) := (Segre.analyticAt_restrict i _).sub analyticAt_const
  have h₀ : q (B.M.chart j x) = 0 := sub_self _
  have ht : AnalyticAt ℂ (fun t => t + u) 0 := analyticAt_id.add analyticAt_const
  have hu : Tendsto (fun t => t + u) (𝓝 0) (𝓝 u) := by
    simpa only [zero_add] using ht.continuousAt.tendsto
  have h := hu.eventually hsect
  have hl := h.mono fun t hy => hg t hy.2
  have hh : B.M.Plot g := ⟨j, hl.mono fun _ hy => hy.1,
    (hs.comp_of_eq ht (zero_add u)).congr (hl.mono fun _ hy => hy.2.symm)⟩
  refine ⟨⟨⟨j, g, q, hh, h₀ ▸ hr.self.2, .of_forall fun _ => mem_univ _, hq, h₀,
    hr.mono fun _ hy _ => hy⟩, i, fun _ => rfl, ?_⟩⟩
  filter_upwards [h, hl] with t ht' hl'
  change B.M.chart j (g t) ∘ i - u = t
  rw [hl'.2, ht'.1, add_sub_cancel_right]

variable {B : ModelObj} {x : B.X} {d : ℕ} (P : CoordinatePlot B x d) (N : ℕ)

structure GraphCurve where
  A : ModelObj
  dim : sdim (whole A.X) = 1
  f : A.X → B.X
  regular : A.M.RegularInCharts B.M f
  c : A.X
  center : f c = x
  lift : ∀ {Q : B.X → Prop}, A.M.Near c (fun y => Q (f y)) → ∀ᶠ t in 𝓝 0, Q (P.g (arc d N t))
  arithmetic : ∀ (hb : B.M.StableOverAlgebraics), Chow.DefinedOverAlgebraics B.M.chow {x} →
    ∃ ha : A.M.StableOverAlgebraics, Chow.DefinedOverAlgebraics A.M.chow {c} ∧
      ∀ σ y, f (ha.act σ y) = hb.act σ (f y)

theorem GraphCurve.nonconstant {P : CoordinatePlot B x d} {N : ℕ} (C : GraphCurve P N)
    (hd : 0 < d) : ∃ u, C.f u ≠ x := by
  by_contra! h
  have hh := C.lift (Q := fun y => y = x) (C.A.M.near_of_forall _ h)
  have ht : Tendsto (arc d N) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero] using (arc_analytic d N 0).continuousAt.tendsto
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht', hg, he⟩ := (hne.and ((hh.and (ht.eventually P.parameters)).filter_mono nhdsWithin_le_nhds)).exists
  rw [hg, P.origin] at he
  exact pow_ne_zero _ ht' (congrFun he.symm ⟨0, hd⟩)

private theorem via_curve {g : ℂ → B.X} (hg : B.M.HolomorphicCurveAt g 0)
    {Q : B.X → Prop} (hq : B.M.Near (g 0) Q) : ∀ᶠ t in 𝓝 0, Q (g t) :=
  hg.continuousAt.eventually ((B.M.eventually_point_iff (g 0) (Q ∘ B.M.value)).mpr hq)

private theorem exists_component {S : Set B.X} (hs : IsClosed S) {g : ℂ → B.X}
    (hg : B.M.HolomorphicCurveAt g 0) (hl : ∀ᶠ t in 𝓝 0, g t ∈ S) :
    ∃ Y ∈ maximalMembers (inside S), ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X) := by
  letI := B.M.noetherian
  have hh : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ Y ∈ maximalMembers (inside S), g t ∈ (Y : Set B.X) := by
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨Y, hy, h⟩ := exists_maximal_inside hs (Z := ZilberPink.point (g t)) (singleton_subset_iff.mpr ht)
    exact ⟨Y, hy, h rfl⟩
  obtain ⟨Y, hy, hf⟩ := (finite_maximalMembers_inside hs).frequently_exists.mp hh.frequently
  obtain ⟨j, hj, F, ha, he⟩ := B.M.chartAnalyticSet_of_isClosed Y.isClosed (g 0)
  have h := via_curve hg he
  have hv : ∀ᶠ t in 𝓝 0, ∀ p ∈ F, p (B.M.chart j (g t)) = 0 := by
    refine (eventually_all_finset _).mpr fun p hp => ?_
    have han := (ha p hp).comp_of_eq (hg.analytic_chart hj) rfl
    apply han.eventually_eq_zero_or_eventually_ne_zero.resolve_right
    intro hn
    obtain ⟨t, hY, ht, hn'⟩ := (hf.and_eventually ((h.filter_mono nhdsWithin_le_nhds).and hn)).exists
    exact hn' (ht.2.mp hY p hp)
  exact ⟨Y, hy, (h.and hv).mono fun t ht => ht.1.2.mpr ht.2⟩

namespace CoordinatePlot

local notation "L" => AffineLine.model ∅
local notation "D" => B.product (LineProduct.base ∅)
local notation "M" => B.M.segre L
local notation "T" => B.M.Product L
local notation "J" => Segre.index P.j (0 : Fin 2)
local notation "K" => Segre.index P.j (1 : Fin 2)

private theorem time_coord (u : T) (h : (M).rep u J ≠ 0) :
    (M).chart J u K = AffineLine.coord u.snd := by
  have hh := B.M.segre_chart_row L (u := u) (j := 0) ((B.M.segre_nonzero_iff L).mp h).1
  exact (congrFun hh 1).trans (congrFun (AffineLine.chart_zero u.snd) 1)

private theorem base_coord (u : T) :
    Segre.col (0 : Fin 2) ((M).chart J u) = B.M.chart P.j u.fst :=
  B.M.segre_chart_col L (show (L).rep u.snd 0 ≠ 0 from one_ne_zero)

private def graphSet : Set T := {u | (M).rep u J ≠ 0 →
  ∀ i, (M).chart J u (Segre.index (P.idx i) 0) - B.M.chart P.j x (P.idx i) =
    (M).chart J u K ^ exponent d N i}

private theorem closed_graphSet : IsClosed (P.graphSet N) := by
  let p := fun i => MvPolynomial.X (Segre.index (P.idx i) 0) -
    MvPolynomial.C (B.M.chart P.j x (P.idx i)) - MvPolynomial.X K ^ exponent d N i
  have h : P.graphSet N = ⋂ i, {u | (M).rep u J ≠ 0 → MvPolynomial.eval ((M).chart J u) (p i) = 0} := by
    ext u
    simp only [graphSet, mem_setOf_eq, mem_iInter, p, map_sub, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    exact forall_comm
  rw [h]
  exact isClosed_iInter fun i => (M).isClosed_chart_equation J (p i)

private theorem defined_graphSet (hb : B.M.StableOverAlgebraics)
    (hx : Chow.DefinedOverAlgebraics B.M.chow {x}) :
    Chow.DefinedOverAlgebraics (M).chow (P.graphSet N) := by
  let h := B.M.stableOverAlgebraics_segre L hb AffineLine.stable
  apply h.defined_of_mapsTo (P.closed_graphSet N)
  intro σ u hu hj i
  have hs : hb.act σ x = x := by simpa using hb.image_eq_of_definedOverAlgebraics hx σ
  have hx' := (hb.chart_act σ (P.recovers.self (mem_univ x)).1).2
  rw [hs] at hx'
  have hj' := (h.chart_act σ.symm hj).1
  rw [h.act_symm, Homeomorph.symm_apply_apply] at hj'
  rw [(h.chart_act σ hj').2, hx']
  simpa only [comp_apply, map_sub, map_pow] using congrArg σ (hu hj' i)

private def parameter (t : ℂ) : T := ⟨P.g (arc d N t), AffineLine.of t (by simp)⟩

private theorem parameter_zero : (P.parameter N 0).fst = x := by
  simp only [parameter, arc_zero, P.center]

private theorem parameter_plot : (M).HolomorphicCurveAt (P.parameter N) 0 := by
  have hj : B.M.rep (P.g 0) P.j ≠ 0 := P.center.symm ▸ (P.recovers.self (mem_univ x)).1
  have ht : Tendsto (arc d N) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero] using (arc_analytic d N 0).continuousAt.tendsto
  have hn : B.M.Near (P.g 0) (fun y => B.M.rep y P.j ≠ 0) := ⟨P.j, hj, univ, univ_mem, fun _ h _ => h⟩
  refine ⟨J, (ht.eventually (P.plot.eventually_of_near hn)).mono fun t hu =>
    (B.M.segre_nonzero_iff L).mpr ⟨hu, one_ne_zero⟩, ?_⟩
  have ha := (P.plot.analytic_chart hj).comp_of_eq (arc_analytic d N 0) (arc_zero d N)
  have hl : AnalyticAt ℂ (fun t : ℂ => (L).chart 0 (P.parameter N t).snd) 0 := by
    simp only [AffineLine.chart_zero, parameter, AffineLine.coord_of]
    refine analyticAt_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_id
  have hh : AnalyticAt ℂ (fun t : ℂ => Segre.tensor (B.M.chart P.j (P.parameter N t).fst)
      ((L).chart 0 (P.parameter N t).snd)) 0 :=
    analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp ha (finProdFinEquiv.symm i).1).mul
      (analyticAt_pi_iff.mp hl (finProdFinEquiv.symm i).2)
  exact hh.congr (.of_forall fun t => (B.M.segre_chart L (P.parameter N t) P.j 0).symm)

private theorem parameter_lands : ∀ᶠ t in 𝓝 0, P.parameter N t ∈ P.graphSet N := by
  have ht : Tendsto (arc d N) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero] using (arc_analytic d N 0).continuousAt.tendsto
  filter_upwards [ht.eventually P.parameters] with t h hj i
  rw [P.projection] at h
  have hb := congrFun (P.base_coord (P.parameter N t)) (P.idx i)
  change (M).chart J (P.parameter N t) (Segre.index (P.idx i) 0) = _ at hb
  rw [hb, P.time_coord _ hj]
  exact congrFun h i

private theorem good {Y : Subvariety T} (hY : (Y : Set T) ⊆ P.graphSet N) :
    P.parameter N 0 ∈ (M).goodCoordinates Y 1 := by
  have hj := (P.recovers.self (mem_univ x)).1
  have hj' : (M).rep (P.parameter N 0) J ≠ 0 := (B.M.segre_nonzero_iff L).mpr
    ⟨(P.parameter_zero N).symm ▸ hj, one_ne_zero⟩
  obtain ⟨U, hU, hu⟩ := P.recovers.in_chart hj
  let π : Vec (B.n*2) → Vec B.n := Segre.col (0 : Fin 2)
  have hc : Continuous π := continuous_pi fun _ => continuous_apply _
  have he : π ((M).chart J (P.parameter N 0)) = B.M.chart P.j x :=
    (P.base_coord _).trans (congrArg (B.M.chart P.j) (P.parameter_zero N))
  refine ⟨J, fun _ => K, hj',
    ((M).notMem_collisionClosure_iff Y.isClosed.isLocallyClosed _ hj').mpr
      ⟨π ⁻¹' U, hc.continuousAt (he.symm ▸ hU), ?_⟩⟩
  have recov (u : T) (hy : u ∈ (Y : Set T)) (hr : (M).rep u J ≠ 0) (ht : (M).chart J u ∈ π ⁻¹' U) :
      P.g (arc d N ((M).chart J u K)) = u.fst := by
    have hr' := (B.M.segre_nonzero_iff L).mp hr
    have h := (hu u.fst hr'.1 ((P.base_coord u) ▸ ht) (mem_univ _)).2
    rw [P.projection, ← P.base_coord u] at h
    exact (congrArg P.g (funext (hY hy hr)).symm).trans h
  rintro t ⟨hy, hz, hr, hs, heq, hne⟩ hu' hv'
  have htime : (M).chart J t.fst K = (M).chart J t.snd K := congrFun heq 0
  apply hne
  apply Product.ext
  · rw [← recov _ hy hr hu', ← recov _ hz hs hv', htime]
  exact AffineLine.coord_injective ((P.time_coord _ hr).symm.trans (htime.trans (P.time_coord _ hs)))

theorem exists_graphCurve : Nonempty (GraphCurve P N) := by
  let b : (D).X := P.parameter N 0
  have hg := P.parameter_plot N
  obtain ⟨Y, hY, hy⟩ := exists_component (B := D) (P.closed_graphSet N) hg (P.parameter_lands N)
  have hb : b ∈ (Y : Set (D).X) := hy.self_of_nhds
  have hG := P.good N hY.1
  have hd : (Order.height Y).toNat = 1 := by
    have upper := (D).M.height_le_of_goodCoordinates hb hG
    have hs : ZilberPink.point b < Y := by
      refine lt_of_le_of_ne (show ZilberPink.point b ≤ Y from singleton_subset_iff.mpr hb) ?_
      intro he
      have hn : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ 0 := self_mem_nhdsWithin
      obtain ⟨t, hn, ht⟩ := (hn.and (hy.filter_mono nhdsWithin_le_nhds)).exists
      rw [← he] at ht
      exact hn (congrArg (fun z : T => AffineLine.coord z.snd) ht)
    have hh := sdim_strictMono (D).smooth.1 hs
    unfold sdim at hh
    omega
  let S := AnchorSpread.piece D Y
  let c : S.B.X := ⟨b, hd.symm ▸ hG, hb⟩
  let f : S.B.X → B.X := fun u => (S.val u).fst
  have hf : S.B.M.RegularInCharts B.M f := (B.M.regular_fst L).comp S.regular
  have hc : f c = x := P.parameter_zero N
  refine ⟨⟨S.B, ?_, f, hf, c, hc, ?_, ?_⟩⟩
  · rw [S.dimension_of_whole]
    change ((Order.height Y).toNat : ℤ) = 1
    rw [hd]; rfl
  · intro Q h
    obtain ⟨i, hi, A, hA, ha⟩ := h
    have hv : b ∈ S.U := c.property.1
    have ht : (D).M.Near b (fun z => z ∈ S.U ∩ (Y : Set (D).X) → Q z.fst) :=
      ⟨i, hi, A, hA, fun z hz hV hZ => ha ⟨z, hZ⟩ hz hV⟩
    have hnear := ((D).M.near_of_isOpen S.isOpen hv).and ht
    filter_upwards [via_curve (B := D) hg hnear, hy] with t ht hy'
    exact ht.2 ⟨ht.1, hy'⟩
  · intro hB hx
    let hD : (D).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre L hB AffineLine.stable
    have h := hD.component_defined (P.closed_graphSet N) (P.defined_graphSet N hB hx) hY
    have hact (σ : ArithmeticAut) : MapsTo (hD.act σ) (Y : Set (D).X) Y :=
      fun u hu => (hD.image_eq_of_definedOverAlgebraics h σ).subset ⟨u, hu, rfl⟩
    let W : Spread.OpenModel D hD Y := ⟨S.U, S.isOpen, S.nonempty,
      fun σ u h' => ⟨hD.mapsTo_goodCoordinates hact _ σ h'.1, hact σ h'.2⟩, inter_subset_left⟩
    have hS : S.B.M.StableOverAlgebraics := W.stable
    have he (σ : ArithmeticAut) (u : S.B.X) :
        S.val (hS.act σ u) = (⟨hB.act σ (S.val u).fst, AffineLine.stable.act σ (S.val u).snd⟩ : T) :=
      ((AnchorSpread.same D Y).act_eq hS hD σ u).trans
        (B.M.act_segre L hB AffineLine.stable σ (S.val u))
    refine ⟨hS, ?_, fun σ y => congrArg Product.fst (he σ y)⟩
    apply hS.defined_of_mapsTo isClosed_singleton
    rintro σ _ rfl
    apply S.embedding.injective
    rw [he]
    apply Product.ext
    · change hB.act σ (f c) = f c
      rw [hc]; simpa using hB.image_eq_of_definedOverAlgebraics hx σ
    · apply AffineLine.coord_injective
      have hzero := congrFun (AffineLine.stable.chart_act σ (x:= (S.val c).snd) (j := 0) (by simp)).2 1
      have hz : AffineLine.coord (S.val c).snd = 0 := rfl
      simpa [hz] using hzero

end CoordinatePlot

end
end ZilberPink.Coordinates.FlagJets
