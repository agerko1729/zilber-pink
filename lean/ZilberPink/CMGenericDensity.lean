import ZilberPink.CMGenericSection
import ZilberPink.CMGenericFlags
import ZilberPink.BKUReturnLocal
import ZilberPink.BKUAnchorSpreadOpen
import ZilberPink.FlagRankSemicontinuity
import ZilberPink.PeriodGerm
import ZilberPink.PeriodSlicePieces

/-!
# CM points where period and orbit dimensions coincide

At a plot of full period rank, a local section lifts arbitrarily
nearby CM flags. The locus of maximal period rank is locally dense.
Together these facts give classical density on any irreducible
subvariety with equal period and orbit dimensions, even at its
singular points. Its CM points determine all continuous germs there.
No field of definition is assumed.
-/

namespace ZilberPink.Coordinates

open Set Filter ComplexGerms Function
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace CMGeneric

variable {r d k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
    {G : Set (Mat r)} {F H : Vec d → Mat r}

theorem frequently_zero_of_section (hG : RationalGroup G)
    (hb : H 0 ∈ orbitFrames a (realIdentityGroup G) B) (hT : hodgeTorus w a (H 0) ⊆ G)
    (hH : ∀ᶠ t in 𝓝 0, Polarized w a Q (H t)) (hF : AnalyticAt ℂ F 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (F t) p = step a (H t) p)
    (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup G) B)
    (hr : RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) (F 0)) 1 k)
    (hk : k ≤ flagRank a F) :
    ∃ᶠ t in 𝓝 0, ∃ h : Polarized w a Q (H t),
      Filtered.rank (parabolicSpace a (H t)) (lieSpace (rational_pointGroup w a (H t) h.basis)) = 0 := by
  obtain ⟨q,hq,hq₀,hsec⟩ := exists_orbitFlags_section hr hF hs hk
  let C := H 0
  have hc := isUnit_iff_ne_zero.mpr hb.1
  let g := fun A : Mat r => A * C⁻¹ * F 0
  have hg : Continuous g := (continuous_id.matrix_mul continuous_const).matrix_mul continuous_const
  have h₀ : g C = F 0 := by simp only [g,C.mul_nonsing_inv hc,one_mul]
  have ht : Tendsto g (𝓝 C) (𝓝 (F 0)) := h₀ ▸ hg.tendsto C
  have hu : Tendsto (q ∘ g) (𝓝 C) (𝓝 0) := hq₀ ▸ hq.continuousAt.tendsto.comp ht
  have hd := continuous_id.matrix_det.continuousAt.eventually_ne hs.self_of_nhds.1
  have hstep (A : Mat r) (p : ℤ) : step a (g A) p = step a A p := by
    change step a (A * C⁻¹ * F 0) p = _
    rw [step_mul_congr _ (he.self_of_nhds p),show H 0 = C from rfl,mul_assoc,C.nonsing_inv_mul hc,mul_one]
  intro hn
  have h := frequently_rank_zero hG hH.self_of_nhds hT
  obtain ⟨A,⟨hA,hz⟩,⟨hdet,hh⟩,hpol,hflags,hneg⟩ :=
    (h.and_eventually ((ht.eventually (hd.and hsec)).and (hu.eventually (hH.and (he.and hn))))).exists
  have hm := hh (mem_orbitFrames_of_step_eq hdet (hstep A) (hG.mem_real_orbit_trans hA hb))
  exact hneg ⟨hpol,hz _ hpol fun p => (hstep A p).symm.trans ((hm p).trans (hflags p))⟩

end CMGeneric

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- The flag is CM and the period differential has maximal rank
in every local chart of the base. -/
def RegularCM (x : B.X) : Prop :=
  V.pointOrbitRank x = 0 ∧ ∀ d (P : B.M.LocalPlot univ x d) (i : B.X), x ∈ V.patch i →
    ∀ F : Vec d → Mat r, HorizontalFrame V.label (V.H i ∘ P.g) F →
      (flagRank V.label F : ℤ) = V.data.p (whole B.X)

private theorem regularCM_of_plot {d : ℕ} {g : Vec d → B.X} {i : B.X} {F : Vec d → Mat r}
    (hg : B.M.Plot g) (hi : g 0 ∈ V.patch i) (hF : HorizontalFrame V.label (V.H i ∘ g) F)
    (hk : V.data.p (whole B.X) ≤ flagRank V.label F) (hr : V.pointOrbitRank (g 0) = 0) :
    V.RegularCM (g 0) := by
  refine ⟨hr,fun l P j hj A hA => ?_⟩
  apply le_antisymm (V.flagRank_le_period P.plot P.lands (P.center.symm ▸ hj) hA)
  exact hk.trans (Int.ofNat_le.mpr (V.flagRank_le_local P hg (Eventually.of_forall fun _ => mem_univ _) hj hi hA hF))

theorem exists_regularCM_near (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X))
    {x : B.X} {J : B.X → Prop} (hJ : B.M.Near x J) :
    ∃ y, J y ∧ V.RegularCM y := by
  let G := V.genericGroup x
  let H := V.H x x
  let O := orbitFrames V.label (realIdentityGroup G) H
  have hG := V.rational_genericGroup B.smooth x
  have hT := V.torus_subset_genericGroup x
  have hH := V.polarized x x (V.covers x)
  have hd := domain_eq_generic_rank V x
  let d := (Order.height (whole B.X)).toNat
  obtain ⟨P⟩ := B.smooth.2.exists_local_plot x
  have hx : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  obtain ⟨F,hF⟩ := V.transversality x _ _ P.plot (P.plot.eventually_of_near (V.openPatch _ _ hx))
  have hh := (V.exists_genericGroup_near B.smooth (V.openPatch x x (V.covers x))).1
  unfold GroupGerm at hh
  have hO : B.M.Near x fun y => V.markedGroup x y ⊆ G ∧ V.H x y ∈ O :=
    (hh.and (V.near_real_orbit_of_subset B.smooth (V.covers x) hG (pointGroup_le _ _ _ hG hT))).mono
      fun y hu => ⟨(hu.1 (mem_univ y)).2, hu.2 (hu.1 (mem_univ y)).2⟩
  have hplots : ∀ y ∈ (whole B.X : Set B.X), ∃ k, Nonempty (B.M.LocalPlot (whole B.X : Set B.X) y k) :=
    fun y _ => ⟨d,B.smooth.2.exists_local_plot y⟩
  have hc : IsPreconnected (B.M.value ⁻¹' (whole B.X : Set B.X)) := by
    letI := B.M.preconnectedSpace_points_iff.mpr B.M.classicallyConnected
    exact isPreconnected_univ
  have hfr := V.frequently_period_rank hc hplots P (V.covers x) hF
  have hO' : B.M.Near (P.g 0) (fun y => V.markedGroup x y ⊆ G ∧ V.H x y ∈ O) := by rwa [P.center]
  have hall := ((P.plot.eventually_of_near (P.center.symm ▸ hJ)).and
    (P.plot.eventually_of_near hO')).and
      (V.eventually_marked_local_plot (Y:=whole B.X) P (V.covers x) hF)
  obtain ⟨t,ht,hnear⟩ := (hfr.and_eventually hall.eventually_nhds).exists
  let g := fun s => P.g (t + s)
  let A := fun s => F (t + s)
  let C := V.H x ∘ g
  have ha : HorizontalFrame V.label C A := hnear.self_of_nhds.2.2.2.2
  have hlim : Tendsto (fun s : Vec d => t+s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (continuous_const_add t).tendsto 0
  have hu := hlim.eventually hnear
  have hC : ∀ᶠ s in 𝓝 0, Polarized V.weight V.label (V.Q x) (C s) :=
    hu.mono fun _ u => V.polarized _ _ u.2.2.2.1
  have hCt : hodgeTorus V.weight V.label (C 0) ⊆ G :=
    (torus_le_pointGroup _ _ _).trans hu.self_of_nhds.1.2.1
  have hA : ∀ᶠ s in 𝓝 0, A s ∈ O :=
    (ha.flags.and hu).mono fun _ u => mem_orbitFrames_of_step_eq u.1.1 u.1.2 u.2.1.2.2
  have hs := hG.regularAt_realOrbit_of_mem hH hT hA.self_of_nhds
  rw [←hd] at hs
  have hk : (V.data.a (whole B.X)).toNat ≤ flagRank V.label A := by
    change (flagRank V.label A : ℤ) = _ at ht
    omega
  have hfr' := CMGeneric.frequently_zero_of_section hG hu.self_of_nhds.1.2.2 hCt hC
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha.analytic i))
    (ha.flags.mono fun _ u => u.2) hA hs hk
  obtain ⟨s,⟨_,hz⟩,⟨⟨hj,_⟩,hp,_,hi,hb⟩,hr⟩ :=
    (hfr'.and_eventually (hu.and (eventually_flagRank_le V.label ha.analytic ha.flags.self_of_nhds.1))).exists
  let f := fun v => P.g (t+s+v)
  have h₀ : f 0 = P.g (t+s) := by simp [f]
  have hr' : V.data.p (whole B.X) ≤ (flagRank V.label (fun v => F (t+s+v)):ℤ) := by
    rw [←ht]
    exact Int.ofNat_le.mpr (by simpa only [A,add_assoc] using hr)
  have hz' : V.pointOrbitRank (f 0) = 0 := by rw [h₀,V.chart_orbitRank hi]; exact hz
  exact ⟨f 0,h₀.symm ▸ hj,V.regularCM_of_plot (g:=f) hp (h₀.symm ▸ hi) hb hr' hz'⟩

theorem dense_regularCM (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    Dense {x : B.M.Points | V.RegularCM (B.M.value x)} := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨y,hy,hc⟩ := V.exists_regularCM_near h ((B.M.eventually_point_iff (B.M.value x) (· ∈ U)).mp hu)
  exact ⟨B.M.point y,hy,hc⟩

/-- Density in the classical topology, including at singular points of `Y`. -/
theorem closure_rank_zero {Y : Subvariety B.X} (h : V.data.a Y ≤ V.data.p Y) :
    closure {x : B.M.Points | B.M.value x ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value x) = 0} =
      B.M.value ⁻¹' (Y : Set B.X) := by
  let P := AnchorSpread.piece B Y
  let W := V.pullback P.regular
  have hw : W.data.a (whole P.B.X) ≤ W.data.p (whole P.B.X) := by
    rw [(V.pullback_ranks P.regular B.smooth _).2,V.pullback_period P.regular B.smooth _,P.image_of_whole]
    exact h
  refine le_antisymm (closure_minimal (fun _ hx => hx.1) (Y.isClosed.preimage B.M.continuous_value)) ?_
  intro x hx
  apply closure_minimal _ isClosed_closure (AnchorSpread.mem_closure_range P hx)
  rintro _ ⟨y,rfl⟩
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨z,hz,hcm⟩ := mem_closure_iff_nhds.mp (W.dense_regularCM hw y) _ (P.regular.onPoints.continuous.continuousAt hu)
  have hy : P.val (P.B.M.value z) ∈ P.U ∩ (Y : Set B.X) := P.range_val ▸ mem_range_self _
  exact ⟨P.regular.onPoints z,hz,hy.2,hcm.1⟩

theorem near_eq_of_rank_zero {Y : Subvariety B.X} (h : V.data.a Y ≤ V.data.p Y)
    {T : Type*} [TopologicalSpace T] [T2Space T] {f g : B.M.Points → T} {x : B.M.Points}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧ ContinuousAt g y)
    (he : ∀ᶠ y in 𝓝 x, B.M.value y ∈ (Y : Set B.X) → V.pointOrbitRank (B.M.value y) = 0 → f y = g y) :
    ∀ᶠ y in 𝓝 x, B.M.value y ∈ (Y : Set B.X) → f y = g y := by
  filter_upwards [hc,he.eventually_nhds] with y hy hh hm
  have hfr : ∃ᶠ t in 𝓝 y, B.M.value t ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value t) = 0 := by
    apply mem_closure_iff_frequently.mp
    change y ∈ closure {t | B.M.value t ∈ (Y : Set B.X) ∧ V.pointOrbitRank (B.M.value t) = 0}
    rw [V.closure_rank_zero h]
    exact hm
  by_contra hn
  have hne : ∀ᶠ z in 𝓝 y, f z ≠ g z :=
    (hy.1.prodMk hy.2) ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hn)
  obtain ⟨t,ht,he',hne⟩ := (hfr.and_eventually (hh.and hne)).exists
  exact hne (he' ht.1 ht.2)

end Variation
end
end ZilberPink.Coordinates
