import ZilberPink.Isolation.Sections
import ZilberPink.ABYDimension
import ZilberPink.UFFiberDimension
import ZilberPink.BKUAnchorGeneral
import ZilberPink.CompactCounts.Counting
import ZilberPink.AffinePrincipalDimension

/-!
# Counting members with a common open set in their projections

Choose a general cut in a classical open set and apply the compact
estimate for optimal points to that section.
-/

/-!
## Optimal points on generic fibers of a fixed regular map

For a member on which the projection preserves dimension, a countable
exceptional family in the target suffices. This controls every point of
the member over a good value. The map need not be proper.
-/

namespace ZilberPink.Coordinates.RankSections
open Set ProjectiveModel
open private avoiding_near from ZilberPink.BKUAnchorGeneral
noncomputable section

variable {B C : ModelObj} {r : ℕ} {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f)
  {V : Variation B.M r} {Y W : Subvariety B.X}

include hf in
/-- The exceptional set for generic relative dimension can contain
the entire member being sampled. Descend on its components as well. -/
private theorem dimension_over (P : Subvariety C.X) (Z : Subvariety B.X) :
    ∃ E : Set (Set C.X), E.Finite ∧ (∀ D ∈ E, IsClosed D ∧ ¬ (P : Set C.X) ⊆ D) ∧
      ∀ t ∉ ⋃₀ E, ∀ R ≤ Z, (R : Set B.X) ⊆ f ⁻¹' {t} → sdim R + sdim P ≤ sdim Z := by
  classical
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) := StrictMono.wellFoundedLT
    (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : TopologicalSpace.Closeds B.X)) (fun _ _ h => h)
  induction Z using (wellFounded_lt (α:=Subvariety B.X)).induction with
  | h Z ih =>
    by_cases hp : P ≤ hf.imageClosure Z
    swap
    · refine ⟨{(hf.imageClosure Z : Set C.X)},finite_singleton _,?_,?_⟩
      · rintro _ rfl; exact ⟨(hf.imageClosure Z).isClosed,hp⟩
      intro t ht R hr he
      obtain ⟨x,hx⟩ := R.isIrreducible.nonempty
      exact (ht ⟨_,rfl,subset_closure ⟨x,hr hx,he hx⟩⟩).elim
    obtain ⟨D,hD,hn,hd⟩ := hf.generic_relative_dim Z
    let A := maximalMembers (inside ((Z : Set B.X) ∩ D))
    letI : Finite A := (finite_maximalMembers_inside (Z.isClosed.inter hD)).to_subtype
    have hlt (Q : A) : Q.val < Z := lt_of_le_of_ne (Q.property.1.trans inter_subset_left)
      (fun h => hn (h ▸ Q.property.1.trans inter_subset_right))
    choose F hF hc hb using fun Q : A => ih Q.val (hlt Q)
    refine ⟨⋃ Q, F Q,finite_iUnion hF,?_,?_⟩
    · intro U hU
      obtain ⟨Q,hQ⟩ := mem_iUnion.mp hU
      exact hc Q U hQ
    intro t ht R hr he
    by_cases hR : (R : Set B.X) ⊆ D
    · obtain ⟨Q,hQ,hle⟩ := exists_maximal_inside (Z.isClosed.inter hD)
        (show R ∈ inside _ from subset_inter hr hR)
      have h := hb ⟨Q,hQ⟩ t (fun ⟨U,hU,hu⟩ => ht ⟨U,mem_iUnion_of_mem ⟨Q,hQ⟩ hU,hu⟩) R hle he
      exact h.trans (sdim_strictMono B.smooth.1 (hlt ⟨Q,hQ⟩)).le
    have h₁ := hd R hr hR
    have h₂ := (sdim_strictMono C.smooth.1).monotone hp
    have h₃ := (sdim_strictMono C.smooth.1).monotone (show hf.imageClosure R ≤ point t from
      closure_minimal (image_subset_iff.mpr he) isClosed_singleton)
    rw [C.point_dim] at h₃
    omega

/-- Every relative or ambient special through the point contains the
member, and competitors in the fiber lose at least its dimension. -/
structure FiberPoint (V : Variation B.M r) (Y W : Subvariety B.X) (f : B.X → C.X) (x : B.X) : Prop where
  member : W ∈ relative V Y
  mem : x ∈ (W : Set B.X)
  minimal : ∀ Z ∈ relative V Y, x ∈ (Z : Set B.X) → W ≤ Z
  ambient : ∀ Z ∈ V.data.special, x ∈ (Z : Set B.X) → W ≤ Z
  bound : ∀ Z ∈ relative V Y, ∀ R ≤ Z, (R : Set B.X) ⊆ f ⁻¹' {f x} → sdim R + sdim W ≤ sdim Z

theorem generic_fiber_points (hW : W ∈ relative V Y) (hd : sdim (hf.imageClosure W) = sdim W) :
    ∃ E : Set (Set C.X), E.Countable ∧ (∀ D ∈ E, IsClosed D ∧ ¬ (hf.imageClosure W : Set C.X) ⊆ D) ∧
      ∀ x ∈ (W : Set B.X), f x ∉ ⋃₀ E → FiberPoint (C:=C) V Y W f x := by
  letI := B.M.noetherian
  let A := relative V Y ∪ V.data.special
  have hA : A.Countable := (countable_relative V Y).union (V.countable_special_smooth B.smooth
    (V.closedTransported B.smooth))
  let H := A ∪ ⋃ Z ∈ A, maximalMembers (inside ((W : Set B.X) ∩ (Z : Set B.X)))
  letI : Countable H := (hA.union (hA.biUnion fun Z _ =>
    (finite_maximalMembers_inside (W.isClosed.inter Z.isClosed)).countable)).to_subtype
  choose F hF hC h using fun Z : H => dimension_over hf (hf.imageClosure W) Z.val
  refine ⟨⋃ Z, F Z,countable_iUnion (fun Z => (hF Z).countable),?_,fun x hx ht => ?_⟩
  · intro D hD
    obtain ⟨Z,hZ⟩ := mem_iUnion.mp hD
    exact hC Z D hZ
  have hb (Z : H) := h Z (f x) (fun ⟨D,hD,hu⟩ => ht ⟨D,mem_iUnion_of_mem Z hD,hu⟩)
  rw [hd] at hb
  have hmin (Z : Subvariety B.X) (hZ : Z ∈ A) (hz : x ∈ (Z : Set B.X)) : W ≤ Z := by
    obtain ⟨R,hr,he⟩ := exists_maximal_inside (W.isClosed.inter Z.isClosed)
      (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx,hz⟩)
    have hr' : R ∈ H := .inr (mem_iUnion₂.mpr ⟨Z,hZ,hr⟩)
    have h' := hb ⟨R,hr'⟩ (point x) he (singleton_subset_iff.mpr rfl)
    rw [B.point_dim,zero_add] at h'
    have he' : R = W := (show R ≤ W from hr.1.trans inter_subset_left).eq_or_lt.resolve_right
      fun hl => (sdim_strictMono B.smooth.1 hl).not_ge h'
    exact he' ▸ hr.1.trans inter_subset_right
  exact ⟨hW,hx,fun Z hz => hmin Z (.inl hz),fun Z hz => hmin Z (.inr hz),fun Z hz => hb ⟨Z,.inl (.inl hz)⟩⟩

/-- Good points occur in every classical neighborhood on the member. -/
theorem exists_fiber_point_near (hW : W ∈ relative V Y) (hd : sdim (hf.imageClosure W) = sdim W)
    {x : B.X} (hx : x ∈ (W : Set B.X)) {P : B.X → Prop} (hp : B.M.Near x P) :
    ∃ y, P y ∧ FiberPoint (C:=C) V Y W f y := by
  obtain ⟨E,hE,hd,hs⟩ := generic_fiber_points hf hW hd
  obtain ⟨y,hy,ht,hn⟩ := avoiding_near B.M W hx hp (hE.image fun D => f ⁻¹' D) (by
    rintro _ ⟨D,hD,rfl⟩
    exact ⟨(hd D hD).1.preimage hf.continuous,fun h => (hd D hD).2
      (closure_minimal (image_subset_iff.mpr h) (hd D hD).1)⟩)
  exact ⟨y,ht,hs y hy (fun ⟨D,hD,hu⟩ => hn ⟨_,mem_image_of_mem _ hD,hu⟩)⟩

variable {x : B.X}

theorem FiberPoint.point_rank (h : FiberPoint (C:=C) V Y W f x) :
    V.data.a (point x) = V.data.a W := by
  have hw : point x ≤ W := singleton_subset_iff.mpr h.mem
  obtain ⟨Z,hZ,ht,he⟩ := exists_relative V (hw.trans h.member.1)
  exact le_antisymm (V.domain_mono hw) ((V.domain_mono (h.minimal Z hZ (ht rfl))).trans_eq he)

/-- Optimality holds inside the entire fiber, even if it is reducible. -/
theorem FiberPoint.optimal (h : FiberPoint (C:=C) V Y W f x)
    (ho : W ∈ optima V.data.e (inside (Y : Set B.X))) :
    point x ∈ optima V.data.e (inside (fiberIn f Y (f x))) := by
  refine ⟨singleton_subset_iff.mpr ⟨ho.1 h.mem,rfl⟩,fun R hr hx => ?_⟩
  obtain ⟨Z,hZ,ht,he⟩ := exists_relative V (show R ≤ Y from hr.trans inter_subset_left)
  have hw := h.minimal Z hZ (ht (hx.le rfl))
  have hd := h.bound Z hZ R ht (hr.trans inter_subset_right)
  have hp := sdim_strictMono B.smooth.1 hx
  rw [B.point_dim] at hp
  have hu := ho.2 Z hZ.1 (lt_of_le_of_ne hw (ne_of_apply_ne sdim (by omega)))
  simp only [Variation.source_defect_sdim,B.point_dim,h.point_rank] at hu ⊢
  omega

/-- At complementary dimension every fiber component through the
marked point is a section in the sense of the rank and defect tests. -/
theorem FiberPoint.toSection (h : FiberPoint (C:=C) V Y W f x)
    (hd : sdim (hf.imageClosure Y) ≤ sdim W) {T : Subvariety B.X}
    (hT : T ∈ maximalMembers (inside (fiberIn f Y (f x)))) (hx : x ∈ (T : Set B.X)) :
    Section V Y W T x := by
  have hl := hf.fiber_dim hT
  have hu : T ≤ Y := hT.1.trans inter_subset_left
  have he : (T : Set B.X) ⊆ f ⁻¹' {f x} := hT.1.trans inter_subset_right
  have hY : Y ∈ relative V Y := ⟨le_rfl,fun _ hz ht => (ht.not_ge hz).elim⟩
  have hb := h.bound Y hY T hu he
  exact ⟨h.member,⟨hu,hx,h.mem,by omega,fun Z hz R hr hrz _ =>
    h.bound Z hz R hrz (Subset.trans hr he)⟩,h.minimal,h.ambient⟩

end
end ZilberPink.Coordinates.RankSections

/-!
## A common linear section through compact pieces

The cut is the Zariski closure of the fiber in the specified chart.
One generic parameter works for every member. To count members by
this method their compact pieces must cover a common open set of
projection values.
-/

namespace ZilberPink.Coordinates.RankSections
open Set Legendre.TriangleCusp ProjectiveModel

open private avoiding_near from ZilberPink.BKUAnchorGeneral
open private CommonCuts.le_of_image_le from ZilberPink.Isolation.Slices
noncomputable section

variable {B : ModelObj} {r d : ℕ}

def chartFiber (Y : Subvariety B.X) (j : Fin B.n) (L : Vec B.n →L[ℂ] Vec d) (u : Vec d) : Set B.X :=
  closure {x ∈ (Y : Set B.X) | B.M.rep x j ≠ 0 ∧ L (B.M.chart j x) = u}

private theorem chart_regular (j : Fin B.n) (L : Vec B.n →L[ℂ] Vec d) (hj : ∀ x, B.M.rep x j ≠ 0) :
    B.M.RegularInCharts (target d).M (fun x => into (L (B.M.chart j x))) := by
  let Q := LinearMap.toMatrix' L.toLinearMap
  let P (i : Fin d) := ∑ k, MvPolynomial.C (Q i k) * MvPolynomial.X k
  have he (i) (v : Vec B.n) : MvPolynomial.eval v (P i) = L v i := by
    simp only [P,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
    exact congrFun (LinearMap.toMatrix'_mulVec L.toLinearMap v) i
  refine fun x => ⟨univ,j,(0:Fin (d+1)),Fin.cons 1 P,fun _ => 1,isOpen_univ,mem_univ x,fun y _ =>
    ⟨hj y,AffinePrincipal.nonzero _ _,?_⟩⟩
  have h : (target d).M.chart (0:Fin (d+1)) (into (L (B.M.chart j y))) =
      Fin.cons 1 (L (B.M.chart j y)) := AffinePrincipal.chart_into _ _
  rw [h]
  exact Fin.cases (by simp) (fun i => by simp [he])

private theorem avoid_on_open {O : Set (Vec d)} (ho : IsOpen O) (hne : O.Nonempty)
    {E : Set (Set (target d).X)} (hc : E.Countable)
    (he : ∀ D ∈ E, IsClosed D ∧ ¬ (whole (target d).X : Set (target d).X) ⊆ D) :
    ∃ u ∈ O, into u ∉ ⋃₀ E := by
  obtain ⟨v,hv⟩ := hne
  let a := fun x : (target d).X => (AffinePrincipal.back 1 x).val
  have ha (x : (target d).X) : into (a x) = x := AffinePrincipal.into_back 1 x
  have hb : a (into v) = v := congrArg Subtype.val (AffinePrincipal.back_into 1 _)
  have hh : Continuous (a ∘ (target d).M.value) :=
    continuous_subtype_val.comp (AffinePrincipal.points (1 : PrimeChart.Pol d)).symm.continuous
  have hp : (target d).M.Near (into v) (fun y => a y ∈ O) :=
    ((target d).M.eventually_point_iff _ _).mp ((ho.preimage hh).mem_nhds (show a (into v) ∈ O from hb.symm ▸ hv))
  obtain ⟨x,_,hx,ht⟩ := avoiding_near (target d).M (whole (target d).X) (mem_univ _) hp hc he
  exact ⟨a x,hx,by rwa [ha]⟩

private theorem cut_on_piece {j : Fin B.n} (L : Vec B.n →L[ℂ] Vec d) (P : SmoothPiece B (whole B.X))
    (hP : range P.val = {x | B.M.rep x j ≠ 0}) {g : P.B.X → (target d).X}
    (hg : P.B.M.RegularInCharts (target d).M g) (he : ∀ x, g x = into (L (B.M.chart j (P.val x))))
    (Y : Subvariety P.B.X) (u : Vec d) :
    P.val ⁻¹' chartFiber (P.regular.imageClosure Y) j L u = fiberIn g Y (into u) := by
  have hm : P.val ⁻¹' (P.regular.imageClosure Y : Set B.X) = (Y : Set P.B.X) :=
    Graph.preimage_closure_image P.embedding Y.isClosed
  have hi : Function.Injective (into : Vec d → (target d).X) := by
    intro x y h
    simpa only [into,AffinePrincipal.back_into] using congrArg (fun x => (AffinePrincipal.back 1 x).val) h
  have hh : {x ∈ (P.regular.imageClosure Y : Set B.X) | B.M.rep x j ≠ 0 ∧ L (B.M.chart j x) = u} =
      P.val '' fiberIn g Y (into u) := by
    apply subset_antisymm
    · rintro x ⟨hx,hj,hu⟩
      obtain ⟨z,rfl⟩ := hP.ge hj
      exact ⟨z,⟨hm.le hx,(he z).trans (congrArg into hu)⟩,rfl⟩
    rintro _ ⟨z,⟨hz,hu⟩,rfl⟩
    exact ⟨hm.ge hz,hP.le (mem_range_self z),hi ((he z).symm.trans hu)⟩
  rw [chartFiber,hh]
  exact Graph.preimage_closure_image P.embedding (hg.closed_fiberIn Y _)

/-- On the chart, all components through the test point satisfy the
lower dimension bound. One parameter gives the upper bound for every
member of the countable competitor list at once. -/
private theorem chart_dimensions (Y : Subvariety B.X) (j : Fin B.n) (L : Vec B.n →L[ℂ] Vec d)
    {H : Set (Subvariety B.X)} (hH : H.Countable) {O : Set (Vec d)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ u ∈ O, ∀ T ∈ maximalMembers (inside (chartFiber Y j L u)), ∀ x ∈ (T : Set B.X), B.M.rep x j ≠ 0 →
      T ≤ Y ∧ sdim Y ≤ sdim T + d ∧
      ∀ Z ∈ H, ∀ R ≤ T, R ≤ Z → x ∈ (R : Set B.X) → sdim R + d ≤ sdim Z := by
  have hy (u) : chartFiber Y j L u ⊆ (Y : Set B.X) := closure_minimal (fun _ h => h.1) Y.isClosed
  let U := {x | B.M.rep x j ≠ 0}
  by_cases hh : ((Y : Set B.X) ∩ U).Nonempty
  swap
  · obtain ⟨u,hu⟩ := hne
    exact ⟨u,hu,fun _ hT x hx hj => (hh ⟨x,hy u (hT.1 hx),hj⟩).elim⟩
  obtain ⟨z,hz,hj⟩ := hh
  have hU : IsOpen U := B.M.isOpen_chartDomain j
  letI := B.irreducible_openPart hU ⟨z,hj⟩
  let P : SmoothPiece B (whole B.X) :=
    ⟨B.openPart hU,Subtype.val,(B.M.sameCoordinates_restrictOpen hU).regular,
      Topology.IsEmbedding.subtypeVal,U,hU,Subtype.range_val.trans (inter_univ _).symm⟩
  obtain ⟨S,hS,_⟩ := OrbitLoss.lift_on_piece P (le_whole Y) (x:=⟨z,hj⟩) hz
  let g := fun x : P.B.X => into (L (B.M.chart j (P.val x)))
  have hg : P.B.M.RegularInCharts (target d).M g := chart_regular (B:=P.B) j L (fun x => x.property)
  let A := P.regular.imageClosure ⁻¹' H
  letI : Countable A := (hH.preimage (show Function.Injective P.regular.imageClosure from
    fun _ _ h => le_antisymm (CommonCuts.le_of_image_le P h.le) (CommonCuts.le_of_image_le P h.ge))).to_subtype
  let Q := whole (target d).X
  have hQ : sdim Q = d := AffinePrincipal.dimension (1 : PrimeChart.Pol d) one_ne_zero
  choose E hE hc hb using fun Z : A => dimension_over hg Q Z.val
  obtain ⟨u,hu,hn⟩ := avoid_on_open ho hne (countable_iUnion fun Z => (hE Z).countable) (by
    intro D hD
    obtain ⟨Z,hZ⟩ := mem_iUnion.mp hD
    exact hc Z D hZ)
  have he : P.val ⁻¹' chartFiber Y j L u = fiberIn g S (into u) := by
    rw [← hS]
    exact cut_on_piece L P Subtype.range_val hg (fun _ => rfl) S u
  refine ⟨u,hu,fun T ht x hx hj => ?_⟩
  let t : P.B.X := ⟨x,hj⟩
  obtain ⟨D,hD,_⟩ := OrbitLoss.lift_on_piece P (le_whole T) (x:=t) hx
  have hmax : D ∈ maximalMembers (inside (fiberIn g S (into u))) := by
    rw [← he]
    refine ⟨fun _ hw => ht.1 (hD.le (subset_closure (mem_image_of_mem _ hw))),fun W hw hl => ?_⟩
    apply ht.2 (P.regular.imageClosure W) (closure_minimal (image_subset_iff.mpr hw) isClosed_closure)
    rw [← hD]
    exact lt_of_le_of_ne (closure_mono (image_mono hl.le)) (fun e => hl.not_ge (CommonCuts.le_of_image_le P e.ge))
  have hlow := hg.fiber_dim hmax
  have hle := (sdim_strictMono (target d).smooth.1).monotone (show hg.imageClosure S ≤ Q from le_whole _)
  rw [← CodimensionTest.dim_piece P S,hS,← CodimensionTest.dim_piece P D,hD] at hlow
  refine ⟨ht.1.trans (hy u),by omega,?_⟩
  intro Z hZ R hr hrz hxR
  obtain ⟨R',heR,_⟩ := OrbitLoss.lift_on_piece P (le_whole R) (x:=t) hxR
  obtain ⟨Z',heZ,_⟩ := OrbitLoss.lift_on_piece P (le_whole Z) (x:=t) (hrz hxR)
  let w : A := ⟨Z',show P.regular.imageClosure Z' ∈ H from heZ.symm ▸ hZ⟩
  have hn' : into u ∉ ⋃₀ E w := fun ⟨D,hD,hw⟩ => hn ⟨D,mem_iUnion_of_mem w hD,hw⟩
  have h₁ := CommonCuts.le_of_image_le P (heR.le.trans (hr.trans hD.ge))
  have h₂ := CommonCuts.le_of_image_le P (heR.le.trans (hrz.trans heZ.ge))
  rw [←heR,←heZ,CodimensionTest.dim_piece,CodimensionTest.dim_piece,←hQ]
  exact hb w _ hn' R' h₂ (Subset.trans h₁ (hmax.1.trans inter_subset_right))

/-- A single chart fiber cuts all relative members of the specified
dimension with the required dimension bounds wherever they meet
the fiber in the chart. This does not assert that they meet it. -/
theorem generic_chart_sections (V : Variation B.M r) (Y : Subvariety B.X) (j : Fin B.n)
    (L : Vec B.n →L[ℂ] Vec d) {O : Set (Vec d)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ u ∈ O, ∀ W ∈ relative V Y, sdim W = d → ∀ x ∈ (W : Set B.X), B.M.rep x j ≠ 0 →
      ∀ T ∈ maximalMembers (inside (chartFiber Y j L u)), x ∈ (T : Set B.X) → Section V Y W T x := by
  letI := B.M.noetherian
  let A := relative V Y
  let F := A ∪ V.data.special
  let H := A ∪ ⋃ W ∈ A, ⋃ Z ∈ F, maximalMembers (inside ((W : Set B.X) ∩ (Z : Set B.X)))
  have hA := countable_relative V Y
  have hF : F.Countable := hA.union (V.countable_special_smooth B.smooth (V.closedTransported B.smooth))
  have hH : H.Countable := hA.union (hA.biUnion fun W _ => hF.biUnion fun Z _ =>
    (finite_maximalMembers_inside (W.isClosed.inter Z.isClosed)).countable)
  obtain ⟨u,hu,h⟩ := chart_dimensions Y j L hH ho hne
  refine ⟨u,hu,fun W hw hd x hx hj T ht hxT => ?_⟩
  obtain ⟨hle,hlow,hbound⟩ := h T ht x hxT hj
  rw [← hd] at hlow hbound
  have hy : Y ∈ A := ⟨le_rfl,fun _ h₁ h₂ => (h₂.not_ge h₁).elim⟩
  have hmin (Z : Subvariety B.X) (hz : Z ∈ F) (hxZ : x ∈ (Z : Set B.X)) : W ≤ Z := by
    obtain ⟨R,hr,he⟩ := exists_maximal_inside (W.isClosed.inter Z.isClosed)
      (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx,hxZ⟩)
    have hr' : R ∈ H := .inr (mem_iUnion₂.mpr ⟨W,hw,mem_iUnion₂.mpr ⟨Z,hz,hr⟩⟩)
    have ht := hbound R hr' (point x) (singleton_subset_iff.mpr hxT) he rfl
    rw [B.point_dim,zero_add] at ht
    have he' : R = W := (show R ≤ W from hr.1.trans inter_subset_left).eq_or_lt.resolve_right
      fun hl => (sdim_strictMono B.smooth.1 hl).not_ge ht
    exact he' ▸ hr.1.trans inter_subset_right
  exact ⟨hw,⟨hle,hxT,hx,le_antisymm (hbound Y (.inl hy) T le_rfl hle hxT) hlow,
    fun Z hz => hbound Z (.inl hz)⟩,fun Z hz => hmin Z (.inl hz),fun Z hz => hmin Z (.inr hz)⟩

/-- For optimal members, all the marked points are optimal in the
whole closed cut. Reducibility of the cut is allowed. -/
theorem generic_chart_optima (V : Variation B.M r) (Y : Subvariety B.X) (j : Fin B.n)
    (L : Vec B.n →L[ℂ] Vec d) {O : Set (Vec d)} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ u ∈ O, ∀ W ∈ optima V.data.e (inside (Y : Set B.X)), sdim W = d →
      ∀ x ∈ (W : Set B.X), B.M.rep x j ≠ 0 → L (B.M.chart j x) = u →
        point x ∈ optima V.data.e (inside (chartFiber Y j L u)) := by
  letI := B.M.noetherian
  obtain ⟨u,hu,h⟩ := generic_chart_sections V Y j L ho hne
  refine ⟨u,hu,fun W hw hd x hx hj he => ⟨singleton_subset_iff.mpr (subset_closure ⟨hw.1 hx,hj,he⟩),?_⟩⟩
  intro R hr hl
  obtain ⟨T,ht,hRT⟩ := exists_maximal_inside (show IsClosed (chartFiber Y j L u) from isClosed_closure) hr
  have hs := h W (relative_of_optimal hw) hd x hx hj T ht (hRT (hl.le rfl))
  exact (hs.optimal hw).2 R hRT hl

end
end ZilberPink.Coordinates.RankSections

namespace ZilberPink.Coordinates.HorizontalDimension

open Set RankSections RationalAdvance
open private RankSections.optimal_input from ZilberPink.Isolation.Atypical
noncomputable section

/-- Transfer a subpower estimate through an injection into a finite union. -/
theorem SubpowerCount.of_finite_cover {X T I : Type} {A : Set X} {D : X → ℕ}
    {F : Set I} (hF : F.Finite) (U : I → Set T) (d : T → ℕ) (hU : ∀ i ∈ F, SubpowerCount (U i) d)
    {f : X → T} (hi : InjOn f A) (h : ∀ x ∈ A, ∃ i ∈ F, f x ∈ U i ∧ d (f x) ≤ D x) :
    SubpowerCount A D := by
  classical
  letI := hF.fintype
  intro ε hε
  choose C hC hc using fun i : F => hU i.val i.property ε hε
  have hp : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ i, C i) + 1,by positivity,?_⟩
  intro H hH S
  let V := fun i : F => {y ∈ U i.val | (d y : ℝ) ≤ H}
  have hv : (⋃ i, V i).Finite := finite_iUnion fun i => (hc i H hH).1
  have hj := hi.mono (show S ⊆ A from fun _ hx => hx.1)
  have hs : f '' S ⊆ ⋃ i, V i := by
    rintro _ ⟨x,⟨hx,hd⟩,rfl⟩
    obtain ⟨i,hi,hu,hb⟩ := h x hx
    exact mem_iUnion_of_mem ⟨i,hi⟩ ⟨hu,(Nat.cast_le.mpr hb).trans hd⟩
  refine ⟨(hv.subset hs).of_finite_image hj,?_⟩
  have hb := (ncard_le_ncard hs hv).trans (ncard_iUnion_le_of_fintype V)
  rw [hj.ncard_image] at hb
  calc
    (S.ncard : ℝ) ≤ ∑ i, ((V i).ncard : ℝ) := by exact_mod_cast hb
    _ ≤ ∑ i, C i * H^ε := Finset.sum_le_sum fun i _ => (hc i H hH).2
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact le_add_of_nonneg_right zero_le_one

variable {B : ModelObj} {r d : ℕ} (V : Variation B.M r) {K : Set B.M.Points}
  {A : Set (Subvariety B.X)}

/-- The portion of the member inside the compact set projects onto O. -/
def CoversOpen (K : Set B.M.Points) (j : Fin B.n) (L : Vec B.n →L[ℂ] Vec d)
    (O : Set (Vec d)) (W : Subvariety B.X) : Prop :=
  sdim W = d ∧ ∀ u ∈ O, ∃ x ∈ (W : Set B.X), B.M.rep x j ≠ 0 ∧
    L (B.M.chart j x) = u ∧ B.M.point x ∈ K

theorem compact_projection_count (Y : Subvariety B.X) (hK : IsCompact K)
    {j : Fin B.n} {L : Vec B.n →L[ℂ] Vec d} {O : Set (Vec d)} (ho : IsOpen O) (hne : O.Nonempty)
    (hA : A ⊆ optima V.data.e (inside (Y : Set B.X))) (hcov : ∀ W ∈ A, CoversOpen K j L O W) :
    SubpowerCount A (lieDenominator V) := by
  classical
  letI := B.M.noetherian
  obtain ⟨u,hu,h⟩ := generic_chart_sections V Y j L ho hne
  let F := maximalMembers (inside (chartFiber Y j L u))
  have hF : F.Finite := finite_maximalMembers_inside isClosed_closure
  have he (W : Subvariety B.X) : ∃ x, W ∈ A → B.M.point x ∈ K ∧ ∃ T ∈ F, Section V Y W T x := by
    by_cases hw : W ∈ A
    swap
    · exact ⟨Classical.arbitrary _,fun ht => (hw ht).elim⟩
    obtain ⟨hd,hp⟩ := hcov W hw
    obtain ⟨x,hx,hj,hx',hxK⟩ := hp u hu
    have hxD : x ∈ chartFiber Y j L u := subset_closure ⟨(hA hw).1 hx,hj,hx'⟩
    obtain ⟨T,hT,hxT⟩ := exists_maximal_inside (show IsClosed (chartFiber Y j L u) from isClosed_closure)
      (show point x ∈ inside _ from singleton_subset_iff.mpr hxD)
    exact ⟨x,fun _ => ⟨hxK,T,hT,h W (relative_of_optimal (hA hw)) hd x hx hj T hT (hxT rfl)⟩⟩
  choose f hf using he
  have hi : InjOn f A := by
    intro W hw Z hz he
    obtain ⟨_,_,_,h₁⟩ := hf W hw
    obtain ⟨_,_,_,h₂⟩ := hf Z hz
    exact le_antisymm (h₁.minimal Z h₂.member (he.symm ▸ h₂.cut.mem_member))
      (h₂.minimal W h₁.member (he ▸ h₁.cut.mem_member))
  let U := fun T => {x | B.M.point x ∈ K ∧ x ∈ optimalPoints V T}
  refine SubpowerCount.of_finite_cover hF U (fun x => lieDenominator V (point x)) ?_ hi ?_
  · intro T _ ε hε
    simpa only [U,optimalPoints,mem_setOf_eq,and_assoc] using compact_optimal_count V T hK ε hε
  intro W hw
  obtain ⟨hk,T,ht,hs⟩ := hf W hw
  exact ⟨T,ht,⟨hk,hs.optimal (hA hw)⟩,
    (denominator_eq_of_same_orbit V (singleton_subset_iff.mpr hs.cut.mem_member) hs.point_rank).le⟩

/-- Pass any restriction of the source count to the maximal atypical
members, including the ones arising from singular period values. -/
theorem subpower_atypical_of_optima {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (h : ∀ Y : Subvariety B.X, SubpowerCount (A ∩ optima V.data.e (inside (Y : Set B.X))) (lieDenominator V)) :
    SubpowerCount (A ∩ maximalMembers (BKU.atypical V hg)) (lieDenominator V) := by
  letI := B.M.noetherian
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have he : BKU.atypical V hg = V.data.atypical (inside D) := by
    rw [BKU.atypical_eq V hg B.smooth hl hp, V.atypicalBySheaf_eq B.smooth hg hl,
      V.atypicalByDimension_eq B.smooth hg hl, Variation.chosenCombined,
      V.chosenImageNumerical_eq, V.imageNumerical_eq_smooth B.smooth, V.pathSpecial_eq_smooth B.smooth]
    ext Z
    simp only [mem_union,mem_setOf_eq,Data.atypical,mem_inter_iff,image_subset_iff,inside,D]
  rw [he]
  have hv := V.domainGeometry B.smooth hg hl
  have hF : (inputs (B:=B) D).Finite := (finite_maximalMembers_inside hv.2.1).insert _
  refine SubpowerCount.of_finite_cover hF (fun Y => A ∩ optima V.data.e (inside (Y : Set B.X)))
    (lieDenominator V) (fun Y _ => h Y) Function.injective_id.injOn ?_
  rintro W ⟨hw,ht⟩
  obtain ⟨Y,hY,ho,_⟩ := RankSections.optimal_input V hv.2.1 hv.2.2 ht
  exact ⟨Y,hY,⟨hw,ho⟩,le_rfl⟩

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter
noncomputable section

/-- The local subpower constants need not be uniform in the ultrafilter. -/
theorem SubpowerCount.of_ultra {X : Type} {A : Set X} {h : X → ℕ}
    (hc : ∀ L : Ultrafilter A, ∃ D ∈ (L : Filter A), SubpowerCount (Subtype.val '' D) h) :
    SubpowerCount A h := by
  let I := {D : Set A // SubpowerCount (Subtype.val '' D) h}
  obtain ⟨F,hF⟩ := finite_cover_of_ultra (𝓟 univ) (fun i : I => i.val) (by
    intro L _
    obtain ⟨D,hD,hs⟩ := hc L
    exact ⟨⟨D,hs⟩,hD⟩)
  refine SubpowerCount.of_finite_cover F.finite_toSet (fun i => Subtype.val '' i.val) h
    (fun i _ => i.property) Function.injective_id.injOn ?_
  intro x hx
  obtain ⟨i,hi,he⟩ := hF (mem_univ (⟨x,hx⟩ : A))
  exact ⟨i,hi,⟨⟨x,hx⟩,he,rfl⟩,le_rfl⟩

end
end ZilberPink.Coordinates.HorizontalDimension
