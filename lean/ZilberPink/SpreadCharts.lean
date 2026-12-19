import ZilberPink.SpreadPairs
import ZilberPink.AAGOpenClosed
import ZilberPink.SingularLocus
import ZilberPink.ABXCuts

/-!
# Smooth arithmetic open sets from coordinate projections

A collision test in a specified number of coordinates gives
a dimension bound. When equality holds, its complement in the
chart admits holomorphic local sections.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open ComplexGerms Set Filter Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
  {Y : Subvariety X} {j : Fin n} {x : X}

def goodCoordinates (S : Set X) (d : ℕ) : Set X :=
  {x | ∃ (j : Fin n) (q : Fin d → Fin n), M.rep x j ≠ 0 ∧ Product.mk x x ∉ closure (M.collisions S j q)}

def coordinateTest (S : Set X) (j : Fin n) (q : Fin d → Fin n) : Set X :=
  {x | M.rep x j ≠ 0 ∧ Product.mk x x ∉ closure (M.collisions S j q)}

theorem isOpen_coordinateTest (S : Set X) (j : Fin n) (q : Fin d → Fin n) : IsOpen (M.coordinateTest S j q) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨h,h'⟩
  have hc : Continuous (fun x : X => (Product.mk x x : M.Product M)) :=
    (M.regular_id.segreMk M.regular_id).continuous
  filter_upwards [(M.isOpen_chartDomain j).mem_nhds h,
    (isClosed_closure.isOpen_compl.preimage hc).mem_nhds h'] with y hy he
  exact ⟨hy,he⟩

theorem StableOverAlgebraics.mapsTo_coordinateTest {M : ProjectiveModel X n} (h : M.StableOverAlgebraics)
    {S : Set X} (hs : ∀ σ, MapsTo (h.act σ) S S) (j : Fin n) (q : Fin d → Fin n) (σ : ArithmeticAut) :
    MapsTo (h.act σ) (M.coordinateTest S j q) (M.coordinateTest S j q) := by
  rintro x ⟨hj,hn⟩
  refine ⟨(h.chart_act σ hj).1,fun he => hn ?_⟩
  have hm := (h.mapsTo_collisions σ.symm (hs σ.symm) (j := j) (q := q)).closure
    ((M.stableOverAlgebraics_segre M h h).act σ.symm).continuous he
  rw [M.act_segre M h h,h.act_symm] at hm
  simpa only [Homeomorph.symm_apply_apply] using hm

theorem coordinateTest_of_open {U A : Set X} {q : Fin d → Fin n} (ho : IsOpen U) {x : X} (hx : x ∈ U)
    (hg : x ∈ M.coordinateTest (U ∩ A) j q) : x ∈ M.coordinateTest A j q := by
  obtain ⟨hj,h⟩ := hg
  refine ⟨hj,fun he => h (mem_closure_iff_frequently.mpr ?_)⟩
  have hu : ∀ᶠ z : M.Product M in 𝓝 (Product.mk x x), z.fst ∈ U ∧ z.snd ∈ U :=
    ((ho.preimage (M.regular_fst M).continuous).inter
      (ho.preimage (M.regular_snd M).continuous)).mem_nhds ⟨hx,hx⟩
  exact ((mem_closure_iff_frequently.mp he).and_eventually hu).mono
    fun _ hz => ⟨⟨hz.2.1,hz.1.1⟩,⟨hz.2.2,hz.1.2.1⟩,hz.1.2.2⟩

theorem isOpen_goodCoordinates (S : Set X) (d : ℕ) : IsOpen (M.goodCoordinates S d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨j,q,h⟩
  exact mem_of_superset ((M.isOpen_coordinateTest S j q).mem_nhds h) fun _ h => ⟨j,q,h⟩

theorem StableOverAlgebraics.mapsTo_goodCoordinates {M : ProjectiveModel X n} (h : M.StableOverAlgebraics)
    {S : Set X} (hs : ∀ σ, MapsTo (h.act σ) S S) (d : ℕ) (σ : ArithmeticAut) :
    MapsTo (h.act σ) (M.goodCoordinates S d) (M.goodCoordinates S d) := by
  rintro x ⟨j,q,hx⟩
  exact ⟨j,q,h.mapsTo_coordinateTest hs j q σ hx⟩

theorem height_le_of_goodCoordinates (hx : x ∈ (Y : Set X)) (hg : x ∈ M.goodCoordinates Y d) :
    (Order.height Y).toNat ≤ d := by
  obtain ⟨j,q,hj,h⟩ := hg
  obtain ⟨U,hU,he⟩ := (M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x hj).mp h
  let F := fun x : X => M.chart j x ∘ q
  have hf : M.GermAnalytic F x :=
    ⟨j,hj,_,Segre.analyticAt_restrict q _,M.near_of_forall _ fun _ => rfl⟩
  have hz : M.GermAnalytic (fun _ => (0 : Vec 0)) x :=
    ⟨j,hj,_,analyticAt_const,M.near_of_forall _ fun _ => rfl⟩
  have hr := sdim_le_of_isolated_cut hx hf hz ⟨j,hj,U,hU,fun y hy h' hy' hf _ =>
    by_contra fun hn => he ⟨y,x⟩ ⟨hy',hx,hy,hj,hf,hn⟩ h' (mem_of_mem_nhds hU)⟩
  unfold sdim at hr
  omega

private theorem zeros_piece (hY : x ∈ (Y : Set X)) (hx : M.rep x j ≠ 0) :
    ZerosAt (M.affinePiece j Y) (M.chart j x) := by
  classical
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x,hY,hx⟩
  let P := M.chartPrime j Y hj
  obtain ⟨F, hF⟩ : P.asIdeal.FG := IsNoetherian.noetherian _
  let g := fun p (w : Vec n) => MvPolynomial.eval w p
  have ha : ZerosAt (PrimeChart.locus P) (M.chart j x) := by
    refine ⟨F.image g, ?_, Eventually.of_forall fun w => ?_⟩
    · rintro _ hf
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
      exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
    · simp only [Finset.forall_mem_image]
      let K := RingHom.ker (MvPolynomial.eval w)
      change P.asIdeal ≤ K ↔ (F : Set (MvPolynomial (Fin n) ℂ)) ⊆ K
      rw [← Ideal.span_le, hF]
  apply ha.congr
  filter_upwards [M.eventually_affinePiece j Y hj hx] with v hv
  exact ⟨hv, fun h => M.affinePiece_subset j Y hj h⟩

private theorem germs_near (hY : x ∈ (Y : Set X)) (hx : M.rep x j ≠ 0)
    {U : Set (Vec n)} (hU : U ∈ 𝓝 (M.chart j x)) :
    ∃ g : Vec (Order.height Y).toNat → Vec n, AnalyticAt ℂ g 0 ∧
      Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ M.affinePiece j Y ∩ U := by
  obtain ⟨D, hD, hn, hreg⟩ := M.generic_immersedPlot_on Y
  have hc : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ D)) := by
    rw [M.closure_diff hD hn]
    exact hY
  have hu : M.Near x (fun y => M.rep y j ≠ 0 ∧ M.chart j y ∈ interior U) :=
    ⟨j, hx, interior U, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU),
      fun _ h h' => ⟨h, h'⟩⟩
  obtain ⟨y, hy, hj, hv⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    ((M.eventually_point_iff x (fun y => M.rep (M.value y) j ≠ 0 ∧
      M.chart j (M.value y) ∈ interior U)).mpr hu)).exists
  obtain ⟨P⟩ := hreg (M.value y) hy.1 hy.2
  have hj₀ : M.rep (P.g 0) j ≠ 0 := by rwa [P.center]
  refine ⟨M.chart j ∘ P.g, P.plot.analytic_chart hj₀, P.injective_chart hj, ?_⟩
  have hn : M.Near (P.g 0) (fun v => M.rep v j ≠ 0 ∧ M.chart j v ∈ U) := by
    rw [P.center]
    exact ⟨j,hj,U,mem_interior_iff_mem_nhds.mp hv,fun _ h h' => ⟨h,h'⟩⟩
  filter_upwards [P.plot.eventually_of_near hn,P.lands] with t h h'
  exact ⟨⟨_,h',h.1,rfl⟩,h.2⟩

/-- A holomorphic local inverse to the given projection coordinates. -/
def HasSectionAt (x : X) (j : Fin n) (q : Fin d → Fin n) : Prop :=
  M.rep x j ≠ 0 ∧ ∃ s : Vec d → Vec n, AnalyticAt ℂ s (M.chart j x ∘ q) ∧
    (∀ᶠ t in 𝓝 (M.chart j x ∘ q), s t ∘ q = t ∧ ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = s t) ∧
    M.Near x (fun y => M.rep y j ≠ 0 ∧ s (M.chart j y ∘ q) = M.chart j y)

theorem section_of_coordinateTest {U : Set X} (ho : IsOpen U)
    (x : ↥(U ∩ (Y : Set X))) {q : Fin d → Fin n} (hdim : (Order.height Y).toNat = d)
    (hg : x.val ∈ M.coordinateTest Y j q) :
    (M.onOpenClosed ho Y.isClosed).HasSectionAt x j q := by
  subst d
  let d := (Order.height Y).toNat
  obtain ⟨hj,h⟩ := hg
  obtain ⟨B,hB,he⟩ := (M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x.val hj).mp h
  obtain ⟨V,hV,hsub⟩ := (M.near_of_isOpen ho x.property.1).in_chart hj
  let W := B ∩ V
  let w := M.chart j x.val
  let A := M.affinePiece j Y ∩ W
  let π : Vec n →L[ℂ] Vec d := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (q i)
  have hW : W ∈ 𝓝 w := inter_mem hB hV
  have hi : InjOn π A := by
    rintro _ ⟨⟨y,hy,hyj,rfl⟩,hyW⟩ _ ⟨⟨z,hz,hzj,rfl⟩,hzW⟩ h
    by_contra hn
    exact he ⟨y,z⟩ ⟨hy,hz,hyj,hzj,h,fun h => hn (congrArg _ h)⟩ hyW.1 hzW.1
  have ha : ZerosAt A w := (M.zeros_piece x.property.2 hj).congr (by
    filter_upwards [hW] with y hy
    exact ⟨fun h => ⟨h,hy⟩,And.left⟩)
  have hm : w ∈ A := ⟨⟨x.val,x.property.2,hj,rfl⟩,mem_of_mem_nhds hW⟩
  have hd (T : Set (Vec n)) (hT : T ∈ 𝓝 w) :
      ∃ g : Vec d → Vec n, AnalyticAt ℂ g 0 ∧
        Function.Injective (fderiv ℂ g 0) ∧ ∀ᶠ t in 𝓝 0, g t ∈ A ∩ T := by
    simpa only [A,inter_assoc] using M.germs_near x.property.2 hj (inter_mem hW hT)
  obtain ⟨s,hs,_,he⟩ := exists_section_of_injOn ha hm hi hd
  refine ⟨hj,s,hs,?_,?_⟩
  · filter_upwards [he] with t ht
    obtain ⟨⟨y,hy,hyj,hy'⟩,hyW⟩ := ht.1
    exact ⟨ht.2,⟨y,hsub y hyj (hy'.symm ▸ hyW.2),hy⟩,hyj,hy'⟩
  refine ⟨j,hj,_,inter_mem hW ((π.continuous.tendsto w).eventually he),fun y hy hy' => ?_⟩
  exact ⟨hy,hi hy'.2.1 ⟨⟨y.val,y.property.2,hy,rfl⟩,hy'.1⟩ hy'.2.2⟩

theorem smooth_on_goodCoordinates {U : Set X} (ho : IsOpen U)
    (hg : U ∩ (Y : Set X) ⊆ M.goodCoordinates Y (Order.height Y).toNat) :
    (M.onOpenClosed ho Y.isClosed).SmoothOfDim (Order.height Y).toNat := by
  intro x
  obtain ⟨j,q,h⟩ := hg x.property
  obtain ⟨hj,s,hs⟩ := M.section_of_coordinateTest (j := j) (q := q) ho x rfl h
  exact ⟨j,hj,q,s,hs⟩

end ZilberPink.Coordinates.ProjectiveModel
