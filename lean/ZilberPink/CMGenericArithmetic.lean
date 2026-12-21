import ZilberPink.CMGenericDensity
import ZilberPink.CMChartArithmetic
import ZilberPink.BKUAnchorSpecials
import ZilberPink.SmoothImmersion
import ZilberPink.SingularLocus

/-!
# Arithmetic special subvarieties through full period charts

When a period plot has rank equal to both the source dimension
and the generic orbit dimension, the flag fiber is locally
isolated. Every special subvariety through that point has orbit
and period dimensions equal to its source dimension. Nearby CM
points on the subvariety are therefore available, and are
algebraic in any stable model. One such point suffices for descent.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Function
open scoped Topology
noncomputable section

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {x : B.X} {Y : Subvariety B.X}

/-- An immersive period chart whose rank also fills the generic domain. -/
def FullPeriodAt (x : B.X) : Prop :=
  ∃ (d : ℕ) (L : B.M.ImmersedPlot (whole B.X) x d) (F : Vec d → Mat r),
    HorizontalFrame V.label (V.H x ∘ L.g) F ∧ flagRank V.label F = d ∧ V.data.a (whole B.X) = d

private theorem fullPeriodAt_of_plot {g : Vec d → B.X} {i : B.X} {F : Vec d → Mat r}
    (hg : B.M.Plot g) (hi : g 0 ∈ V.patch i) (hF : HorizontalFrame V.label (V.H i ∘ g) F)
    (hk : sdim (whole B.X) ≤ flagRank V.label F) (ha : V.data.a (whole B.X) = sdim (whole B.X)) :
    V.FullPeriodAt (g 0) := by
  obtain ⟨L⟩ := B.smooth.2.immersedPlot (g 0)
  have hx : L.g 0 ∈ V.patch (g 0) := L.center.symm ▸ V.covers _
  obtain ⟨A,hA⟩ := V.transversality (g 0) _ _ L.plot (L.plot.eventually_of_near (V.openPatch _ _ hx))
  have ht := V.flagRank_le_local L.toLocalPlot hg (Eventually.of_forall fun _ => mem_univ _) (V.covers _) hi hA hF
  have hh := (V.flagRank_le_period L.plot L.lands hx hA).trans ((V.period_le_domain _).trans_eq ha)
  refine ⟨_,L,A,hA,?_,ha⟩
  unfold sdim at hk hh
  omega

theorem near_fullPeriodAt (h : V.FullPeriodAt x) : B.M.Near x V.FullPeriodAt := by
  obtain ⟨d,L,F,hF,hr,ha⟩ := h
  have hd : sdim (whole B.X) = d := congrArg (fun j : ℕ => (j:ℤ)) (B.M.immersedPlot_dimension L).symm
  apply L.toLocalPlot.near_of_eventually
  filter_upwards [V.eventually_marked_local_plot L.toLocalPlot (V.covers x) hF,
    eventually_flagRank_le V.label hF.analytic hF.flags.self_of_nhds.1] with t ht hk
  let g := fun u => L.g (t+u)
  have h₀ : g 0 = L.g t := by simp [g]
  have he : sdim (whole B.X) ≤ (flagRank V.label (fun u => F (t+u)):ℤ) := by
    exact hd.le.trans (Int.ofNat_le.mpr (hr.ge.trans hk))
  have hi : g 0 ∈ V.patch x := h₀.symm ▸ ht.2.2.1
  exact h₀ ▸ V.fullPeriodAt_of_plot (g:=g) ht.1 hi ht.2.2.2 he (ha.trans hd.symm)

theorem isOpen_fullPeriodAt : IsOpen {y : B.M.Points | V.FullPeriodAt (B.M.value y)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact (B.M.eventually_point_iff (B.M.value y) _).mpr (V.near_fullPeriodAt hy)

theorem period_eq_dim_of_fullPeriodAt (hf : V.FullPeriodAt x) (hx : x ∈ (Y : Set B.X)) :
    V.data.p Y = sdim Y := by
  obtain ⟨_,L,_,hF,hr,_⟩ := hf
  have h := V.isolated_flag_of_immersive L.toLocalPlot hF hr
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (B.M.nonzero x)
  exact le_antisymm (V.period_le_source B.smooth Y)
    (sub_nonpos.mp (V.subperiod_fiber_bound B.smooth hx (l:=0) Fin.elim0 hj
      (h.mono fun _ hz hp _ => hz hp)))

theorem special_ranks_of_fullPeriodAt (hf : V.FullPeriodAt x) (hx : x ∈ (Y : Set B.X))
    (hY : Y ∈ V.data.special) : V.data.p Y = sdim Y ∧ V.data.a Y = sdim Y := by
  have hp := V.period_eq_dim_of_fullPeriodAt hf hx
  have hr := V.period_le_domain Y
  obtain ⟨d,L,_,_,_,ha⟩ := hf
  have hd : sdim (whole B.X) = d := congrArg (fun j : ℕ => (j:ℤ)) (B.M.immersedPlot_dimension L).symm
  have hc : sdim (whole B.X) - sdim Y ≤ V.data.a (whole B.X) - V.data.a Y :=
    (V.data_bounds B.smooth).codim_le hY (le_whole Y)
  exact ⟨hp,by omega⟩

variable (hb : B.M.StableOverAlgebraics)

include hb in
/-- The smaller variety need not be smooth, special or defined over the algebraic numbers. -/
theorem frequently_algebraicCM_of_fullPeriodAt (h : V.FullPeriodAt x) (hx : x ∈ (Y : Set B.X))
    (hy : V.data.a Y ≤ sdim Y) :
    ∃ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value t) = 0 ∧
      point (B.M.value t) ∈ V.data.special ∧ B.M.AlgebraicPoint (B.M.value t) := by
  have ha := hy.trans_eq (V.period_eq_dim_of_fullPeriodAt h hx).symm
  have hfr : ∃ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value t) = 0 := by
    apply mem_closure_iff_frequently.mp
    change B.M.point x ∈ closure {t | B.M.value t ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value t) = 0}
    rw [V.closure_rank_zero ha]
    exact hx
  refine (hfr.and_eventually (V.isOpen_fullPeriodAt.mem_nhds h)).mono ?_
  rintro t ⟨⟨ht,hz⟩,_,L,_,hF,hr,hd⟩
  exact ⟨ht,hz,V.special_point_of_immersive_flag hz L.toLocalPlot hF hr,V.algebraic_of_full_chart hb L hF hr hd hz⟩

include hb in
theorem exists_algebraicPoint_of_full_chart (L : B.M.ImmersedPlot (whole B.X) x d) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H x ∘ L.g) F) (hr : flagRank V.label F = d)
    (ha : V.data.a (whole B.X) = d) (hx : x ∈ (Y : Set B.X)) (hy : V.data.a Y ≤ sdim Y) :
    ∃ y ∈ (Y : Set B.X), B.M.AlgebraicPoint y := by
  obtain ⟨y,hy',_,_,h⟩ := (V.frequently_algebraicCM_of_fullPeriodAt hb ⟨d,L,F,hF,hr,ha⟩ hx hy).exists
  exact ⟨B.M.value y,hy',h⟩

include hb in
theorem special_defined_of_fullPeriodAt (h : V.FullPeriodAt x) (hx : x ∈ (Y : Set B.X))
    (hY : Y ∈ V.data.special) : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  have hd := (V.special_ranks_of_fullPeriodAt h hx hY).2
  obtain ⟨t,ht,_,_,ha⟩ := (V.frequently_algebraicCM_of_fullPeriodAt hb h hx hd.le).exists
  rw [←V.pathSpecial_eq_smooth B.smooth] at hY
  exact (V.pathSpecial_defined_iff_arithmetic_point hb hY).mpr
    ⟨B.M.value t,ht,(hb.singleton_iff_algebraicPoint _).mpr ha⟩

include hb in
theorem arithmetic_specials_of_fullPeriodAt (h : ∀ x, V.FullPeriodAt x) : V.ArithmeticSpecials := by
  intro Y hY
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  exact V.special_defined_of_fullPeriodAt hb (h x) hx hY

include hb in
/-- The period map may have critical points. Only the generic rank
is required to achieve the common source and orbit dimensions here. -/
theorem dense_algebraicCM (ha : V.data.a (whole B.X) = sdim (whole B.X))
    (hp : V.data.p (whole B.X) = sdim (whole B.X)) :
    Dense {t : B.M.Points | V.RegularCM (B.M.value t) ∧ point (B.M.value t) ∈ V.data.special ∧
      B.M.AlgebraicPoint (B.M.value t)} := by
  refine (V.dense_regularCM (ha.trans hp.symm).le).mono ?_
  intro y hy
  let x := B.M.value y
  obtain ⟨L⟩ := B.smooth.2.immersedPlot x
  have hx : L.g 0 ∈ V.patch x := L.center.symm ▸ V.covers _
  obtain ⟨F,hF⟩ := V.transversality x _ _ L.plot (L.plot.eventually_of_near (V.openPatch _ _ hx))
  have he := (hy.2 _ L.toLocalPlot x (V.covers x) F hF).trans hp
  have hr := Int.ofNat_inj.mp he
  exact ⟨hy,V.special_point_of_immersive_flag hy.1 L.toLocalPlot hF hr,V.algebraic_of_full_chart hb L hF hr ha hy.1⟩

include hb in
/-- Even when the period map has critical points, its algebraic
special singletons determine continuous germs on a filling base
of the same dimension as the domain. -/
theorem near_eq_of_algebraicCM (ha : V.data.a (whole B.X) = sdim (whole B.X))
    (hp : V.data.p (whole B.X) = sdim (whole B.X)) {x : B.M.Points}
    {T : Type*} [TopologicalSpace T] [T2Space T] {f g : B.M.Points → T}
    (hc : ∀ᶠ t in 𝓝 x, ContinuousAt f t ∧ ContinuousAt g t)
    (he : ∀ᶠ t in 𝓝 x, point (B.M.value t) ∈ V.data.special →
      B.M.AlgebraicPoint (B.M.value t) → V.pointOrbitRank (B.M.value t) = 0 → f t = g t) :
    f =ᶠ[𝓝 x] g := by
  filter_upwards [hc,he.eventually_nhds] with y hy hh
  by_contra hn
  have hne : ∀ᶠ z in 𝓝 y, f z ≠ g z :=
    (hy.1.prodMk hy.2) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hn)
  have hd := mem_closure_iff_frequently.mp (V.dense_algebraicCM hb ha hp y)
  obtain ⟨t,⟨hreg,hsp,halg⟩,h,hne⟩ := (hd.and_eventually (hh.and hne)).exists
  exact hne (h hsp halg hreg.1)

end
end ZilberPink.Coordinates.Variation
