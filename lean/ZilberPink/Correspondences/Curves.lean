import ZilberPink.CurveBoundaryCover
import ZilberPink.ComparisonTensorPowers
import ZilberPink.BKUBranchLocus

/-!
# Dominant correspondences on two smooth complex curves

On dense opens of both curves, push the entire systems to punctured
lines. Pullback of the two direct images has a local quotient onto
the original pair. A rank drop on a correspondence persists on its
projected image. Each proper projected image admits only finitely
many divisorial lifts.
-/

namespace ZilberPink.Coordinates.Variation
open Function Set ProjectiveModel
noncomputable section
variable {A B C D : ModelObj} {r s : ℕ}

/-- Dominance in both coordinates and a loss of at least two in
the orbit dimension of the joint system. -/
def coupledCurves (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight) :
    Set (Subvariety (A.product B).X) :=
  {Y | (A.M.regular_fst B.M).imageClosure Y = whole A.X ∧
      (A.M.regular_snd B.M).imageClosure Y = whole B.X ∧
      (V.productSum W hw).data.a Y + 2 ≤ (V.productSum W hw).data.a (whole _)}

namespace Coupled

private theorem restriction (A : ModelObj) (ha : sdim (whole A.X) = 1) :
    ∃ F : A.M.LineRestriction, IsOpen (range F.curve.f) := by
  letI := A.M.t1
  rcases subsingleton_or_nontrivial A.X with h|h
  · let x := Classical.arbitrary A.X
    have he : whole A.X = point x :=
      le_antisymm (fun y _ => h.elim y x) (le_whole _)
    rw [he, A.point_dim] at ha
    omega
  letI := h
  obtain ⟨E, hi, hl, _⟩ := A.M.exists_embedded_surjective_curve A.smooth
  obtain ⟨q, ⟨H⟩⟩ := E.proj.exists_charts
  exact ⟨⟨E, q, H⟩, isClosed_compl_iff.mp
    (SurjectiveCurve.cofinite_of_embedding A.M E ha.le hi.injective hl).isClosed⟩

private theorem surface (ha : sdim (whole A.X) = 1) (hb : sdim (whole B.X) = 1) :
    sdim (whole (A.product B).X) = 2 := by
  change sdim (whole (A.M.Product B.M)) = 2
  rw [←A.M.productVariety_whole B.M, A.M.sdim_productVariety, ha, hb]
  norm_num

private theorem image_compose {f : A.X → B.X} {g : B.X → C.X}
    (hf : A.M.RegularInCharts B.M f) (hg : B.M.RegularInCharts C.M g) (Y : Subvariety A.X) :
    hg.imageClosure (hf.imageClosure Y) = (hg.comp hf).imageClosure Y := by
  apply SetLike.coe_injective
  change closure (g '' closure (f '' (Y : Set A.X))) = closure ((g ∘ f) '' (Y : Set A.X))
  rw [image_comp]
  exact Subset.antisymm (closure_minimal (image_closure_subset_closure_image hg.continuous) isClosed_closure)
    (closure_mono (image_mono subset_closure))

/-- Lift a subvariety meeting an open image to an irreducible
component over it. -/
private theorem lift {f : C.X → A.X} (hf : C.M.RegularInCharts A.M f)
    (ho : IsOpen (range f)) (Y : Subvariety A.X) (hm : ¬ (Y : Set A.X) ⊆ (range f)ᶜ) :
    ∃ Z, hf.imageClosure Z = Y := by
  letI := C.M.noetherian
  obtain ⟨S, hS, hc, hi, he⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
    (Y.isClosed.preimage hf.continuous)
  letI := hS.to_subtype
  let Z : S → Subvariety C.X := fun U => ⟨U.val, hi _ U.property, hc _ U.property⟩
  let T := fun U => (hf.imageClosure (Z U) : Set A.X)
  have ht (U) : IsClosed (T U) := (hf.imageClosure (Z U)).isClosed
  have hh : (Y : Set A.X) ⊆ (range f)ᶜ ∪ ⋃ U, T U := by
    intro x hx
    by_cases h : x ∈ range f
    · obtain ⟨u, rfl⟩ := h
      have hu : u ∈ f ⁻¹' (Y : Set A.X) := hx
      rw [he] at hu
      obtain ⟨U, hU, hu⟩ := hu
      exact .inr (mem_iUnion.mpr ⟨⟨U, hU⟩, subset_closure ⟨u, hu, rfl⟩⟩)
    exact .inl h
  have h := (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _
    ho.isClosed_compl (isClosed_iUnion_of_finite ht) hh).resolve_left hm
  obtain ⟨U, hU⟩ := Cover.one_member Y.isIrreducible T ht (fun x hx => mem_iUnion.mp (h hx))
  exact ⟨Z U, le_antisymm (closure_minimal (image_subset_iff.mpr (he.symm ▸
    subset_sUnion_of_mem U.property)) Y.isClosed) hU⟩

variable {f : C.X → A.X} {g : D.X → B.X} (hf : C.M.RegularInCharts A.M f) (hg : D.M.RegularInCharts B.M g)

private def prod (f : C.X → A.X) (g : D.X → B.X) (u : (C.product D).X) : (A.product B).X :=
  ⟨f u.fst, g u.snd⟩

include hf hg in
private theorem regular : (C.product D).M.RegularInCharts (A.product B).M (prod f g) :=
  (hf.comp (C.M.regular_fst D.M)).segreMk (hg.comp (C.M.regular_snd D.M))

private theorem range_prod : range (prod f g) =
    Product.fst ⁻¹' range f ∩ Product.snd ⁻¹' range g := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨u, he⟩
    exact ⟨⟨u.fst, congrArg Product.fst he⟩, ⟨u.snd, congrArg Product.snd he⟩⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact ⟨⟨u, v⟩, Product.ext hu hv⟩

private theorem open_prod (ho : IsOpen (range f)) (hp : IsOpen (range g)) : IsOpen (range (prod f g)) := by
  rw [range_prod]
  exact (ho.preimage (A.M.regular_fst B.M).continuous).inter (hp.preimage (A.M.regular_snd B.M).continuous)

private theorem meets {Y : Subvariety (A.product B).X} (ho : IsOpen (range f)) (hp : IsOpen (range g))
    (h₁ : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h₂ : (A.M.regular_snd B.M).imageClosure Y = whole B.X) :
    ¬ (Y : Set (A.product B).X) ⊆ (range (prod f g))ᶜ := by
  rw [range_prod]
  intro h
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _
    (ho.preimage (A.M.regular_fst B.M).continuous).isClosed_compl
    (hp.preimage (A.M.regular_snd B.M).continuous).isClosed_compl
    (fun _ hy => not_and_or.mp (h hy)) with h|h
  · have hk : ((A.M.regular_fst B.M).imageClosure Y : Set A.X) ⊆ (range f)ᶜ :=
      closure_minimal (image_subset_iff.mpr h) ho.isClosed_compl
    rw [h₁] at hk
    exact hk (mem_univ _) (mem_range_self (Classical.arbitrary C.X))
  have hk : ((A.M.regular_snd B.M).imageClosure Y : Set B.X) ⊆ (range g)ᶜ :=
    closure_minimal (image_subset_iff.mpr h) hp.isClosed_compl
  rw [h₂] at hk
  exact hk (mem_univ _) (mem_range_self (Classical.arbitrary D.X))

private theorem left (Z : Subvariety (C.product D).X) :
    (A.M.regular_fst B.M).imageClosure ((regular hf hg).imageClosure Z) =
      hf.imageClosure ((C.M.regular_fst D.M).imageClosure Z) :=
  (image_compose (A := C.product D) (B := A.product B) (C := A) (regular hf hg) _ Z).trans
    (image_compose (A := C.product D) (B := C) (C := A) _ hf Z).symm

private theorem right (Z : Subvariety (C.product D).X) :
    (A.M.regular_snd B.M).imageClosure ((regular hf hg).imageClosure Z) =
      hg.imageClosure ((C.M.regular_snd D.M).imageClosure Z) :=
  (image_compose (A := C.product D) (B := A.product B) (C := B) (regular hf hg) _ Z).trans
    (image_compose (A := C.product D) (B := D) (C := B) _ hg Z).symm

private theorem dominant (hc : sdim (whole C.X) ≤ sdim (whole A.X)) {Z : Subvariety C.X}
    (hz : hf.imageClosure Z = whole A.X) : Z = whole C.X := by
  by_contra hn
  have hh := sdim_strictMono C.smooth.1 (lt_of_le_of_ne (le_whole Z) hn)
  have h := hf.sdim_imageClosure_le Z
  rw [hz] at h
  omega

private theorem onto {P : Finset ℂ} (H : A.M.CurveProjection P) : Surjective H.f := by
  intro x
  obtain ⟨u, hu⟩ := H.onto ((AffineLine.model P).point x)
  exact ⟨A.M.value u, congrArg (AffineLine.model P).value hu⟩

variable (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)
    (F : A.M.LineRestriction) (G : B.M.LineRestriction)

private theorem quotient :
    (((F.variation V).productSum (G.variation W) hw).pullback
      (regular (A := ClosedFamily.plane F.curve.P) (B := ClosedFamily.plane G.curve.P)
        F.curve.proj.regular G.curve.proj.regular)).LocalHodgeQuotient
      ((V.productSum W hw).pullback (regular (A := A) (B := B) F.curve.regular G.curve.regular)) := by
  let U := F.variation V
  let T := G.variation W
  refine LocalHodgeQuotient.of_pointwise (F.curve.C.product G.curve.C).smooth rfl (fun z => ?_)
  obtain ⟨P, hP⟩ := (G.charts.quotient (W.pullback G.curve.regular)).pointwise z.snd
  obtain ⟨Q, hQ⟩ := (F.charts.quotient (V.pullback F.curve.regular)).pointwise z.fst
  let a := G.curve.proj.f z.snd
  let b := G.curve.f z.snd
  let c := F.curve.proj.f z.fst
  let d := F.curve.f z.fst
  change P.Compatible W.weight T.label (T.H a a) W.label (W.H b b) at hP
  change Q.Compatible V.weight U.label (U.H c c) V.label (V.H d d) at hQ
  rw [←hw] at hQ
  exact ⟨P.plus Q, hP.plus hQ (T.polarized a a (T.covers a)).basis (W.polarized b b (W.covers b)).basis
    (U.polarized c c (U.covers c)).basis (V.polarized d d (V.covers d)).basis⟩

end Coupled

/-- For two given variations of the same weight on smooth curves,
only finitely many correspondences dominant over both curves lose
at least two orbit dimensions. The fixed parts are unrestricted. -/
theorem coupledCurves_finite (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)
    (ha : sdim (whole A.X) = 1) (hb : sdim (whole B.X) = 1) :
    (V.coupledCurves (A := A) (B := B) W hw).Finite := by
  obtain ⟨F, hF⟩ := Coupled.restriction A ha
  obtain ⟨G, hG⟩ := Coupled.restriction B hb
  let C := F.curve.C
  let D := G.curve.C
  let L := ClosedFamily.plane F.curve.P
  let M := ClosedFamily.plane G.curve.P
  let K := C.product D
  let H := L.product M
  let U := F.variation V
  let T := G.variation W
  let f := Coupled.prod (A := A) (B := B) F.curve.f G.curve.f
  let g := Coupled.prod (A := L) (B := M) F.curve.proj.f G.curve.proj.f
  let hf : K.M.RegularInCharts (A.product B).M f :=
    Coupled.regular (A := A) (B := B) F.curve.regular G.curve.regular
  let hg : K.M.RegularInCharts H.M g :=
    Coupled.regular (A := L) (B := M) F.curve.proj.regular G.curve.proj.regular
  have ho : IsOpen (range f) := Coupled.open_prod (A := A) (B := B) hF hG
  have hfd : DenseRange f := ho.dense (range_nonempty f)
  have h₁ := Coupled.onto (A := C) F.curve.proj
  have h₂ := Coupled.onto (A := D) G.curve.proj
  have hgs : Surjective g := by
    rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := h₁ x
    obtain ⟨v, rfl⟩ := h₂ y
    exact ⟨⟨u, v⟩, rfl⟩
  have hc : sdim (whole C.X) = 1 := by simp only [C, sdim, ←F.curve.proj.smooth.eq_height, Nat.cast_one]
  have hd : sdim (whole D.X) = 1 := by simp only [D, sdim, ←G.curve.proj.smooth.eq_height, Nat.cast_one]
  let S := U.coupledCurves (A := L) (B := M) T hw
  have hS : S.Finite := U.coupled_finite T hw
  let R := fun Y : Subvariety H.X => {Z : Subvariety K.X |
    (Z : Set K.X) ⊆ g ⁻¹' (Y : Set H.X) ∧ sdim (whole K.X) ≤ sdim Z + 1}
  have hR (Y) (hY : Y ∈ S) : (R Y).Finite := by
    apply BKU.finite_in_closed K (Y.isClosed.preimage hg.continuous)
    intro he
    have hh : Y = whole H.X := by
      apply le_antisymm (le_whole _)
      rintro y _
      obtain ⟨z, rfl⟩ := hgs y
      exact he.ge (mem_univ z)
    have h := hY.2.2
    rw [hh] at h
    exact (show ∀ a : ℤ, ¬ a + 2 ≤ a by omega) _ h
  refine ((hS.biUnion hR).image hf.imageClosure).subset ?_
  rintro Y ⟨hy, hz, hl⟩
  obtain ⟨Z, hZ⟩ := Coupled.lift (C := K) (A := A.product B) hf ho Y
    (Coupled.meets (A := A) (B := B) hF hG hy hz)
  have hu : (C.M.regular_fst D.M).imageClosure Z = whole C.X := by
    apply Coupled.dominant (C := C) (A := A) F.curve.regular (hc.trans ha.symm).le
    rw [←Coupled.left F.curve.regular G.curve.regular Z, hZ, hy]
  have hv : (C.M.regular_snd D.M).imageClosure Z = whole D.X := by
    apply Coupled.dominant (C := D) (A := B) G.curve.regular (hd.trans hb.symm).le
    rw [←Coupled.right F.curve.regular G.curve.regular Z, hZ, hz]
  have hp : hg.imageClosure Z ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Coupled.left (A := L) (B := M) F.curve.proj.regular G.curve.proj.regular Z, hu,
        F.curve.proj.regular.imageClosure_whole h₁.denseRange]
    · rw [Coupled.right (A := L) (B := M) F.curve.proj.regular G.curve.proj.regular Z, hv,
        G.curve.proj.regular.imageClosure_whole h₂.denseRange]
    have hq : ((U.productSum T hw).pullback hg).LocalHodgeQuotient ((V.productSum W hw).pullback hf) :=
      Coupled.quotient V W hw F G
    have hh := (hq.projectionRanks_imageClosures
      K.smooth H.smooth (A.product B).smooth (le_whole Z)).increment
    erw [hZ, hg.imageClosure_whole hgs.denseRange, hf.imageClosure_whole hfd] at hh
    exact (show ∀ a b c d : ℤ, a - c ≤ b - d → c + 2 ≤ d → a + 2 ≤ b by omega) _ _ _ _ hh hl
  have hm := (C.M.regular_fst D.M).sdim_imageClosure_le Z
  rw [hu, hc] at hm
  have hk : sdim (whole K.X) = 2 := Coupled.surface hc hd
  exact ⟨Z, mem_iUnion₂.mpr ⟨_, hp, fun u hu => subset_closure ⟨u, hu, rfl⟩,
    hk.le.trans ((show ∀ n : ℤ, 1 ≤ n → 2 ≤ n + 1 by omega) _ hm)⟩, hZ⟩

end
end ZilberPink.Coordinates.Variation

/-!
## The atypical correspondences between two curves

The dimension inequality implies a loss of at least two. The
inverse image of the singular locus at the chosen level is a
proper closed set and contains only finitely many divisors.
-/

namespace ZilberPink.Coordinates.BKU
open Set
noncomputable section

/-- Subvarieties of the product dominant over both factors. -/
def dominatingBoth (A B : ModelObj) : Set (Subvariety (A.product B).X) :=
  {Y | (A.M.regular_fst B.M).imageClosure Y = whole A.X ∧
      (A.M.regular_snd B.M).imageClosure Y = whole B.X}

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s) (hw : W.weight = V.weight)
    (ha : sdim (whole A.X) = 1) (hb : sdim (whole B.X) = 1)
    {z : (A.product B).X} {Γ : Subgroup (RationalChange (s+r))}
    (hg : (V.productSum W hw).monodromyGroup z ≤ Γ)
    (hl : (V.productSum W hw).DomainLevel (A.product B).smooth z Γ)

include ha hb hl in
/-- For the reduced analytic period closures properness is unnecessary. -/
theorem dominatingBoth_finite_analytic :
    (dominatingBoth A B ∩ (V.productSum W hw).atypicalByDimension hg).Finite := by
  refine finite_divisors_of_period_drop (A.product B) (V.productSum W hw) hg hl _ ?_ ?_
  · intro Y hY
    have h := (A.M.regular_fst B.M).sdim_imageClosure_le Y
    rw [hY.1, ha] at h
    change sdim (whole (A.M.Product B.M)) ≤ _
    rw [←A.M.productVariety_whole B.M, A.M.sdim_productVariety, ha, hb]
    exact add_le_add h le_rfl
  refine (V.coupledCurves_finite W hw ha hb).subset ?_
  exact fun _ h => ⟨h.1.1, h.1.2, (V.productSum W hw).loss_ge_two_of_image_defect_lt (A.product B).smooth h.2⟩

include ha hb hl in
/-- All atypical members dominant over both smooth curves, including
those whose image lies entirely in the singular locus. -/
theorem dominatingBoth_finite (hp : IsProperMap ((V.productSum W hw).hodgePeriodMap hg (A.product B).smooth)) :
    (dominatingBoth A B ∩ atypical (V.productSum W hw) hg).Finite := by
  erw [atypical_eq (V.productSum W hw) hg (A.product B).smooth hl hp,
    Variation.atypicalBySheaf_eq _ (A.product B).smooth hg hl]
  exact dominatingBoth_finite_analytic V W hw ha hb hg hl

end
end ZilberPink.Coordinates.BKU

/-!
## A uniform fiber bound for a finite family of curve correspondences

A proper irreducible closed subset of the product of two curves
has dimension at most one. If its projection to the second curve
is dominant, each fiber is finite and the component count gives
one bound even at branch points or outside the projection image.
-/

namespace ZilberPink.Coordinates.ModelObj
open Set ProjectiveModel
noncomputable section
variable {A B : ModelObj} (ha : sdim (whole A.X) = 1) (hb : sdim (whole B.X) = 1)
include ha hb

theorem correspondence_fiber {Y : Subvariety (A.product B).X}
    (hp : Y ≠ whole _) (hd : (A.M.regular_snd B.M).imageClosure Y = whole B.X) :
    ∃ N : ℕ, ∀ y : B.X,
      let T := {x : A.X | Product.mk x y ∈ (Y : Set (A.product B).X)}
      T.Finite ∧ T.ncard ≤ N := by
  let E := A.product B
  let p : E.X → B.X := Product.snd
  have hf : E.M.RegularInCharts B.M p := A.M.regular_snd B.M
  have hdim : sdim Y ≤ 1 := by
    have ht : sdim (whole E.X) = 2 := by
      change sdim (whole (A.M.Product B.M)) = 2
      rw [← A.M.productVariety_whole B.M, A.M.sdim_productVariety, ha, hb]
      norm_num
    have h := sdim_strictMono E.smooth.1 (lt_of_le_of_ne (le_whole Y) hp)
    rw [ht] at h
    omega
  obtain ⟨N, hN⟩ := hf.bound_components_fiberIn Y
  refine ⟨N, fun y => ?_⟩
  let F := fiberIn p Y y
  have hc : IsClosed F := hf.closed_fiberIn Y y
  have hh : F.Finite := by
    apply E.M.finite_proper_curve hdim hc inter_subset_left
    intro h
    have he : hf.imageClosure Y ≤ ZilberPink.point y :=
      closure_minimal (image_subset_iff.mpr (h.trans inter_subset_right)) isClosed_singleton
    have hm := (sdim_strictMono B.smooth.1).monotone he
    change hf.imageClosure Y = whole B.X at hd
    rw [hd, hb, B.point_dim] at hm
    omega
  have hlim := E.M.ncard_le_components_of_finite_at hc Subset.rfl
    (fun _ _ _ hz _ => hh.subset hz)
  let q : E.X → A.X := Product.fst
  have hT : {x : A.X | Product.mk x y ∈ (Y : Set E.X)} ⊆ q '' F :=
    fun x hx => ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
  refine ⟨(hh.image q).subset hT, (ncard_le_ncard hT (hh.image q)).trans ?_⟩
  exact (ncard_image_le hh).trans (hlim.2.trans (hN y).2)

theorem correspondence_fibers {C : Set (Subvariety (A.product B).X)} (hc : C.Finite)
    (hp : ∀ Y ∈ C, Y ≠ whole _)
    (hd : ∀ Y ∈ C, (A.M.regular_snd B.M).imageClosure Y = whole B.X) :
    ∃ N : ℕ, ∀ y : B.X,
      let T := {x : A.X | ∃ Y ∈ C, Product.mk x y ∈ (Y : Set (A.product B).X)}
      T.Finite ∧ T.ncard ≤ N := by
  classical
  letI := hc.fintype
  choose N hN using fun Y : C => correspondence_fiber ha hb (hp _ Y.property) (hd _ Y.property)
  refine ⟨∑ Y, N Y, fun y => ?_⟩
  let T := fun Y : C => {x : A.X | Product.mk x y ∈ (Y.val : Set (A.product B).X)}
  have hf : (⋃ Y, T Y).Finite := finite_iUnion fun Y => (hN Y y).1
  have hT : {x : A.X | ∃ Y ∈ C, Product.mk x y ∈ (Y : Set (A.product B).X)} ⊆ ⋃ Y, T Y := by
    rintro x ⟨Y, hY, hx⟩
    exact mem_iUnion.mpr ⟨⟨Y, hY⟩, hx⟩
  exact ⟨hf.subset hT, (ncard_le_ncard hT hf).trans
    ((ncard_iUnion_le_of_fintype T).trans (Finset.sum_le_sum fun Y _ => (hN Y y).2))⟩

end
end ZilberPink.Coordinates.ModelObj
