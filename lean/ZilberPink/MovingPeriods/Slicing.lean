import ZilberPink.MovingPeriods.Powers
import ZilberPink.Geometric.PeriodZero
import ZilberPink.Geometric.Positive

/-!
# Lifting dense families of excessive subvarieties

In each member remove the images of the finitely many components of
its preimage that fail to dominate it. Every remaining point lifts
only to dominating components. The reduced union is still dense, so
its inverse image under a dominant regular map is dense as well.
-/

namespace ZilberPink.Coordinates.SliceGain

open RankSections Set Function WeightedVariation
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} {r : ℕ} {w : ℤ}

theorem dense_locus_pullback (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)
    {F : Set (Subvariety B.X)} (hF : Dense (locus F)) :
    Dense (locus {Y | hf.imageClosure Y ∈ F}) := by
  letI := A.M.noetherian
  let H := locus {Y | hf.imageClosure Y ∈ F}
  let G := {y | f ⁻¹' {y} ⊆ H}
  have hs : locus F ⊆ closure G := by
    intro z hz
    obtain ⟨Z, hZ, hz⟩ := mem_iUnion₂.mp hz
    let D := f ⁻¹' (Z : Set B.X)
    have hc : IsClosed D := Z.isClosed.preimage hf.continuous
    let T := {Y ∈ maximalMembers (inside D) | hf.imageClosure Y ≠ Z}
    letI : Finite T := ((finite_maximalMembers_inside hc).subset (show T ⊆ _ from fun _ hy => hy.1)).to_subtype
    let M := ⋃ Y : T, (hf.imageClosure Y.val : Set B.X)
    have hM : IsClosed M := isClosed_iUnion_of_finite fun Y => (hf.imageClosure Y.val).isClosed
    have hn : ¬ (Z : Set B.X) ⊆ M := by
      intro hle
      obtain ⟨Y, hY⟩ := Cover.one_member Z.isIrreducible (fun Y : T => (hf.imageClosure Y.val : Set B.X))
        (fun Y => (hf.imageClosure Y.val).isClosed) (fun y hy => mem_iUnion.mp (hle hy))
      exact Y.property.2 (le_antisymm (closure_minimal (image_subset_iff.mpr Y.property.1.1) Z.isClosed) hY)
    apply mem_closure_iff.mpr
    intro O ho he
    obtain ⟨y, hy, hyO, hyM⟩ := Z.isIrreducible.2 _ _ ho hM.isOpen_compl ⟨z, hz, he⟩ (not_subset.mp hn)
    refine ⟨y, hyO, fun u hu => ?_⟩
    have hfy : f u = y := hu
    obtain ⟨Y, hY, huY⟩ := exists_maximal_inside hc
      (show point u ∈ inside D from singleton_subset_iff.mpr (show f u ∈ (Z : Set B.X) from hfy.symm ▸ hy))
    have hy' : y ∈ (hf.imageClosure Y : Set B.X) := subset_closure ⟨u, huY rfl, hfy⟩
    have hEq : hf.imageClosure Y = Z := by
      by_contra hne
      exact hyM (mem_iUnion_of_mem (⟨Y, hY, hne⟩ : T) hy')
    exact mem_iUnion₂.mpr ⟨Y, show hf.imageClosure Y ∈ F from hEq.symm ▸ hZ, huY rfl⟩
  have hg : Dense G := fun x => closure_minimal hs isClosed_closure (hF x)
  have h₁ : G ⊆ (hf.imageClosure (whole A.X) : Set B.X) := by
    rw [hf.imageClosure_whole hd]
    exact subset_univ _
  have he := hf.closure_preimage_dense (whole A.X) h₁ (fun x _ => hg x)
  change closure (univ ∩ f ⁻¹' G) = univ at he
  rw [univ_inter] at he
  have hh : Dense (f ⁻¹' G) := dense_iff_closure_eq.mpr he
  refine hh.mono ?_
  intro x hx
  exact hx rfl

/-- The extra test can impose arbitrary conditions on source and period
dimensions, including positive dimension and zero period. -/
theorem dense_excessive_pullback (V : Variation B.M r) (hf : A.M.RegularInCharts B.M f)
    (hd : DenseRange f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) {P : ℤ → ℤ → Prop}
    (h : Dense (locus {Y ∈ excessive V (whole B.X) | P (sdim Y) (V.data.p Y)})) :
    Dense (locus {Y ∈ excessive (V.pullback hf) (whole A.X) | P (sdim Y) ((V.pullback hf).data.p Y)}) := by
  have he (Y : Subvariety A.X) : (V.pullback hf).data.e Y = V.data.e (hf.imageClosure Y) := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, (V.pullback_ranks hf B.smooth Y).2,
      hf.sdim_imageClosure_of_finite_fibers hfin]
  refine (dense_locus_pullback hf hd h).mono ?_
  intro x hx
  obtain ⟨Y, ⟨⟨_, hY⟩, hP⟩, hx⟩ := mem_iUnion₂.mp hx
  refine mem_iUnion₂.mpr ⟨Y, ⟨⟨le_whole _, ?_⟩, ?_⟩, hx⟩
  · rwa [he, he, hf.imageClosure_whole hd]
  rwa [V.pullback_period hf B.smooth, ← hf.sdim_imageClosure_of_finite_fibers hfin Y]

theorem exists_level (V : Variation B.M r) (hw : V.OrbitFromMonodromy) {P : ℤ → ℤ → Prop}
    (hd : Dense (locus {Y ∈ excessive V (whole B.X) | P (sdim Y) (V.data.p Y)})) (l : ℕ) [NeZero l] :
    ∃ (A : ModelObj) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      DenseRange f ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧ sdim (whole A.X) = sdim (whole B.X) ∧
      (V.pullback hf).OrbitFromMonodromy ∧
      (∀ y : A.X, ∀ e ∈ (V.pullback hf).monodromyGroup y, e.Principal l) ∧
      Dense (locus {Y ∈ excessive (V.pullback hf) (whole A.X) | P (sdim Y) ((V.pullback hf).data.p Y)}) ∧
      ∃ j, ∀ x, A.M.rep x j ≠ 0 := by
  obtain ⟨A, f, hf, hdom, hfin, hl, hdim⟩ := NeatPower.exists_principal V l
  obtain ⟨S, j, hj⟩ := CodimensionTest.affine_piece A (whole A.X)
  let g := hf.comp S.regular
  have hg : DenseRange (f ∘ S.val) :=
    hdom.comp (dense_iff_closure_eq.mpr S.closure_range) hf.continuous
  have hh (y : B.X) : ((f ∘ S.val) ⁻¹' {y}).Finite := by
    change (S.val ⁻¹' (f ⁻¹' {y})).Finite
    exact (hfin y).preimage S.embedding.injective.injOn
  refine ⟨S.B, _, g, hg, hh, S.dimension_of_whole.trans hdim, NeatPower.orbit_pullback V hw g hg,
    ?_, dense_excessive_pullback V g hg hh hd, j, hj⟩
  exact fun y e he => hl (S.val y) e ((V.pullback hf).pullback_monodromyGroup_le S.regular y he)

theorem exists_positive (W : WeightedVariation B.M w) (hw : W.V.OrbitFromMonodromy)
    (hd : Dense (locus {Z ∈ excessive W.V (whole B.X) | 0 < sdim Z})) :
    ∃ (A : ModelObj) (U : WeightedVariation A.M w) (z : A.X), sdim (whole A.X) = sdim (whole B.X) ∧
      U.V.OrbitFromMonodromy ∧ NeatLevel (U.V.monodromyGroup z) ∧
      Dense (locus {Z ∈ excessive U.V (whole A.X) | 0 < sdim Z}) := by
  obtain ⟨A, _, hf, _, _, hdim, hm, hl, hden, _⟩ := exists_level W.V hw (P := fun d _ => 0 < d) hd 3
  let z := Classical.arbitrary A.X
  exact ⟨A, pullback hf W, z, hdim, hm, neatLevel_of_principal (.inl rfl) (hl z), hden⟩

theorem exists_contracted (W : WeightedVariation B.M w) (hw : W.V.OrbitFromMonodromy)
    (hd : Dense (locus {Z ∈ excessive W.V (whole B.X) | 0 < sdim Z ∧ W.V.data.p Z = 0})) :
    ∃ (A : ModelObj) (U : WeightedVariation A.M w) (z : A.X), sdim (whole A.X) = sdim (whole B.X) ∧
      U.V.OrbitFromMonodromy ∧ NeatLevel (U.V.monodromyGroup z) ∧
      Dense (locus {Z ∈ excessive U.V (whole A.X) | 0 < sdim Z ∧ U.V.data.p Z = 0}) ∧
      ∃ j, ∀ x, A.M.rep x j ≠ 0 := by
  obtain ⟨A, _, hf, _, _, hdim, hm, hl, hden, hj⟩ :=
    exists_level W.V hw (P := fun d p => 0 < d ∧ p = 0) hd 3
  let z := Classical.arbitrary A.X
  exact ⟨A, pullback hf W, z, hdim, hm, neatLevel_of_principal (.inl rfl) (hl z), hden, hj⟩

end
end ZilberPink.Coordinates.SliceGain

/-!
## Positive-dimensional source drops contracted by a represented system

On a dense open the finite period tests preserve source defect
differences at maximal excessive members. One test contracts a
dense family when the positive-dimensional drops are dense.
-/

namespace ZilberPink.Coordinates.SliceGain

open Set WeightedVariation RankSections HorizontalDimension
open private WeightedVariation.exists_stationary_rank WeightedVariation.stationary_add_moving
  from ZilberPink.Geometric.PeriodZero
noncomputable section

variable {B : ModelObj} (W : WeightedVariation B.M 0)
local notation "E" => whole B.X

theorem represented_moving (hw : W.V.OrbitFromMonodromy) (R : WeightedVariation B.M 0)
    (hr : W.V.LocalHodgeRepresentation R.V) : R.V.OrbitFromMonodromy := by
  obtain ⟨z, hz⟩ := hw
  obtain ⟨C, hC, hp, ha⟩ := WeightedVariation.exists_stationary_rank (B := B) R z
  have hJ : W.V.LocalHodgeRepresentation (C.plus W).V := representation_pair (hr.trans hC) (.refl _)
  have hb := (WeightedVariation.stationary_add_moving C W z hp).trans (hJ.orbit_le E)
  rw [hz] at hb
  have ht : R.V.monodromyOrbitRank z ≤ R.V.data.a E :=
    (Filtered.rank_mono _ (R.V.lie_algebraicMonodromy_le B.smooth z)).trans_eq (R.V.domain_eq_generic_rank z).symm
  exact ⟨z, by omega⟩

theorem contracted_test {z : B.X} (hw : W.V.OrbitFromMonodromy)
    (hn : NeatLevel (W.V.monodromyGroup z))
    (hd : Dense (locus {Z ∈ excessive W.V E | 0 < sdim Z})) :
    ∃ R : WeightedVariation B.M 0, W.V.LocalHodgeRepresentation R.V ∧ R.V.OrbitFromMonodromy ∧
      Dense (locus {Z ∈ excessive R.V E | 0 < sdim Z ∧ R.V.data.p Z = 0}) := by
  obtain ⟨F, O, ho, hne, hF, hT⟩ := finite_exact_tests (B := B) W hn
  let S := fun R : ↥F => locus {Z ∈ excessive R.val.V E | 0 < sdim Z ∧ R.val.V.data.p Z = 0}
  have hS : Dense (⋃ R, S R) := by
    intro t
    refine mem_closure_iff.mpr fun U hu ht => ?_
    obtain ⟨a, ha⟩ := hne
    obtain ⟨x, _, hx⟩ := (whole B.X).isIrreducible.2 U O hu ho ⟨t, mem_univ t, ht⟩ ⟨a, mem_univ a, ha⟩
    obtain ⟨y, ⟨hy, hyO⟩, hA⟩ := mem_closure_iff.mp (hd x) _ (hu.inter ho) hx
    obtain ⟨Z, ⟨hZ, hpos⟩, hyZ⟩ := mem_iUnion₂.mp hA
    have hi := sdim_strictMono B.smooth.1
    obtain ⟨Y, hY, hZY⟩ := exists_maximal_above sdim (excessive W.V E) (sdim E)
      (fun _ h => hi.monotone h.1) (fun _ _ _ _ h => hi h) hZ
    have hweak := source_optima_subset_weak (B := B) W.V _ (optimal_of_excessive hY)
    obtain ⟨R, hR, hp, _, _, hr⟩ := hT Y hweak ⟨y, hZY hyZ, hyO⟩
    have hY' : Y ∈ excessive R.V E := by
      have hh := hY.1.2
      refine ⟨le_whole _, ?_⟩
      simp only [Variation.source_defect_sdim] at hh ⊢
      rw [hr Y le_rfl, hr E (le_whole _)] at hh
      omega
    refine ⟨y, hy, mem_iUnion_of_mem (⟨R, hR⟩ : ↥F) ?_⟩
    exact mem_iUnion₂.mpr ⟨Y, ⟨hY', hpos.trans_le (hi.monotone hZY), hp⟩, hZY hyZ⟩
  obtain ⟨R, hR⟩ := dense_select (B := B) hS
  exact ⟨R.val, hF _ R.property, represented_moving W hw R.val (hF _ R.property), hR⟩

end
end ZilberPink.Coordinates.SliceGain

/-!
## Periods on a divisor crossed by contracted members

If the period is constant on the divisor and on every member
crossing it, they all lie in the same closed period fiber. A
divisor in a proper closed fiber is a component, so away from
the other components no such crossing is possible.
-/

namespace ZilberPink.Coordinates.SliceGain
open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "E" => whole B.X

theorem crossing_period {C : Subvariety B.X} (hd : sdim E ≤ sdim C + 1)
    {A : Set (Subvariety B.X)} (hA : ∀ W ∈ A, V.data.p W = 0)
    (hc : (C : Set B.X) ⊆ closure {x ∈ (C : Set B.X) |
      ∃ W ∈ A, x ∈ (W : Set B.X) ∧ ¬ W ≤ C}) (hp : 0 < V.data.p E) : 0 < V.data.p C := by
  by_contra! h
  have hz : V.data.p C = 0 := le_antisymm h (Int.natCast_nonneg _)
  obtain ⟨z, hzC⟩ := C.isIrreducible.1
  let P := V.chosenPeriodMap (z := z) le_rfl
  let F := {y | P y = P z}
  have hF : IsClosed F := PeriodSymmetry.isClosed_coincident B.M.regular_id (B.M.regular_const B.M z)
    B.smooth V B.smooth le_rfl (V.monodromy_domainLevel B.smooth z)
  have hC : C ∈ maximalMembers (inside F) := by
    refine ⟨fun _ hx => V.chosenPeriodMap_constant_on le_rfl B.smooth hz hx hzC, fun W hW hcw => ?_⟩
    have he : W = E := (le_whole W).eq_or_lt.resolve_right fun hwe => by
      have := sdim_strictMono B.smooth.1 hcw
      have := sdim_strictMono B.smooth.1 hwe
      omega
    have he' := V.period_eq_zero_of_chosenPeriodMap_constant (z := z) le_rfl
      (fun _ ha _ hb => (hW ha).trans (hW hb).symm)
    rw [he] at he'
    exact hp.ne' he'
  letI := B.M.noetherian
  obtain ⟨D, hD, hn, hu⟩ := exists_component_isolation hF hC
  apply hn
  refine hc.trans (closure_minimal ?_ hD)
  rintro x ⟨hx, W, hW, hxW, hwc⟩
  by_contra hxD
  obtain ⟨y, hy, hyC, hyD⟩ := W.isIrreducible.2 _ _ C.isClosed.isOpen_compl hD.isOpen_compl
    (not_subset.mp hwc) ⟨x, hxW, hxD⟩
  have he : P y = P x := V.chosenPeriodMap_constant_on le_rfl B.smooth (hA W hW) hy hxW
  exact (hu (he.trans (hC.1 hx))).elim hyC hyD

/-- At neat level the finitely many detecting periods move on
such a divisor. Maximal orbit dimension then preserves the monodromy orbit dimension. -/
theorem crossing_monodromy {z : B.X} (hn : NeatLevel (V.monodromyGroup z))
    {C : Subvariety B.X} (hd : sdim E ≤ sdim C + 1) (ha : V.data.a C = V.data.a E)
    {A : Set (Subvariety B.X)} (hA : ∀ W ∈ A, V.data.p W = 0)
    (hc : (C : Set B.X) ⊆ closure {x ∈ (C : Set B.X) |
      ∃ W ∈ A, x ∈ (W : Set B.X) ∧ ¬ W ≤ C}) :
    V.restrictedMonodromyRank C = V.monodromyOrbitRank z := by
  obtain ⟨L, hL, hV, _, h⟩ := V.exists_detecting_factors (B := B) hn
  refine h.2 C ha fun U hu => crossing_period U.V hd ?_ hc (hL U hu).positive
  have ht := hV.trans (WeightedVariation.quotient_of_mem hu).representation
  exact fun W hW => le_antisymm ((ht.period_le B.smooth W).trans_eq (hA W hW)) (Int.natCast_nonneg _)

end
end ZilberPink.Coordinates.SliceGain

/-!
## Cutting dense contracted families while preserving monodromy rank

Use a coordinate which varies along a dense subfamily. The
chosen fiber component has maximal orbit dimension. A dense
subset of the component lies on members crossing the section.
-/

namespace ZilberPink.Coordinates.SliceGain
open Set RankSections WeightedVariation GenericSlice
open private OrbitLoss.sweptBy OrbitLoss.exists_dense_coordinate from ZilberPink.Isolation.Slices
open OrbitLoss
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {A : Set (Subvariety B.X)}
local notation "S" => whole B.X

private def crossings (A : Set (Subvariety B.X)) (C : Subvariety B.X) : Set B.X :=
  {x ∈ (C : Set B.X) | ∃ W ∈ A, ¬ W ≤ C ∧ ∃ T ≤ C, T ≤ W ∧ x ∈ (T : Set B.X) ∧ sdim W ≤ sdim T + 1}

private theorem divisor {f : B.X → Line}
    (hf : B.M.RegularInCharts (AffineLine.model ∅) f) (hs : Dense (OrbitLoss.sweptBy A f)) :
    ∃ C : Subvariety B.X, sdim S = sdim C + 1 ∧ V.data.a C = V.data.a S ∧
      (C : Set B.X) ⊆ closure (crossings A C) := by
  letI := B.M.noetherian
  letI := (AffineLine.model ∅).t1
  have hw : Swept f (OrbitLoss.sweptBy A f) := by
    rintro x ⟨W, ha, hx, hn⟩
    exact ⟨W, hx, fun _ h => ⟨W, ha, h, hn⟩, hn⟩
  obtain ⟨_, W, _, _, hn⟩ := hs.nonempty
  have hv : ¬ (range f).Subsingleton := fun h =>
    hn (fun _ hx _ hy => h (image_subset_range _ _ hx) (image_subset_range _ _ hy))
  obtain ⟨t, ht, C, hC, hd, ha⟩ := CodimensionTest.exists_slice V hf hv (countable_exceptions hf hs hw)
  have hcl : f ⁻¹' {t} ⊆ closure (OrbitLoss.sweptBy A f ∩ f ⁻¹' {t}) := not_not.mp ht
  obtain ⟨E, hE, hCE, hcov⟩ := exists_component_isolation (isClosed_singleton.preimage hf.continuous) hC
  have hsub : OrbitLoss.sweptBy A f ∩ f ⁻¹' {t} ⊆ closure (crossings A C) ∪ E := by
    rintro x ⟨⟨Z, hZ, hxZ, hnZ⟩, hxt⟩
    by_cases he : x ∈ E
    · exact Or.inr he
    obtain ⟨T, hT, hxT⟩ := exists_maximal_inside (hf.closed_fiberIn Z t)
      (show point x ∈ inside (ProjectiveModel.fiberIn f Z t) from singleton_subset_iff.mpr ⟨hxZ, hxt⟩)
    have hle : T ≤ C := by
      by_contra hh
      obtain ⟨y, hy, hy₁, hy₂⟩ := T.isIrreducible.2 _ _ C.isClosed.isOpen_compl hE.isOpen_compl
        (not_subset.mp hh) ⟨x, hxT rfl, he⟩
      exact (hcov (hT.1 hy).2).elim hy₁ hy₂
    have hl := hf.fiber_dim hT
    have hu := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure Z))
    rw [AffineLine.sdim_whole] at hu
    have hzc : ¬ Z ≤ C := fun h => hnZ (by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact (hC.1 (h hy)).trans (hC.1 (h hz)).symm)
    exact Or.inl (subset_closure ⟨hle (hxT rfl), Z, hZ, hzc, T, hle, fun _ h => (hT.1 h).1, hxT rfl, by omega⟩)
  have hcomp : C ∈ maximalMembers (inside (ProjectiveModel.fiberIn f S t)) := by
    change C ∈ maximalMembers (inside (univ ∩ f ⁻¹' {t}))
    rwa [univ_inter]
  have hl := hf.fiber_dim hcomp
  have hu := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hf.imageClosure S))
  rw [AffineLine.sdim_whole] at hu
  refine ⟨C, by omega, ha, ?_⟩
  by_contra hh
  obtain ⟨x, hx, hx₁, hx₂⟩ := C.isIrreducible.2 _ _ isClosed_closure.isOpen_compl hE.isOpen_compl
    (not_subset.mp hh) (not_subset.mp hCE)
  exact (closure_minimal hsub (isClosed_closure.union hE) (hcl (hC.1 hx))).elim hx₁ hx₂

theorem cut (W : WeightedVariation B.M 0) {z : B.X} (hw : W.V.OrbitFromMonodromy)
    (hn : NeatLevel (W.V.monodromyGroup z)) {j : Fin B.n} (hj : ∀ x, B.M.rep x j ≠ 0)
    (h : Dense (locus {Z ∈ excessive (B := B) W.V S | 0 < sdim Z ∧ W.V.data.p Z = 0})) :
    ∃ (D : ModelObj) (U : WeightedVariation D.M 0), sdim (whole D.X) < sdim S ∧
      U.V.OrbitFromMonodromy ∧ Dense (locus (excessive (B := D) U.V (whole D.X))) := by
  let F := {Z ∈ excessive (B := B) W.V S | 0 < sdim Z ∧ W.V.data.p Z = 0}
  obtain ⟨i, hi⟩ := OrbitLoss.exists_dense_coordinate W.V hj (A := F) (fun _ hZ => hZ.2.1) h
  obtain ⟨C, hd, ha, hc⟩ := divisor W.V (CodimensionTest.regular_coord hj i) hi
  have hm : W.V.restrictedMonodromyRank C = W.V.monodromyOrbitRank z := by
    refine crossing_monodromy W.V hn hd.le ha (A := F) (fun _ hZ => hZ.2.2) (hc.trans (closure_mono ?_))
    rintro x ⟨hx, Z, hZ, hz, T, _, ht, hxT, _⟩
    exact ⟨hx, Z, hZ, ht hxT, hz⟩
  let P := AnchorSpread.piece B C
  let U := pullback P.regular W
  have hU : U.V.OrbitFromMonodromy := by
    let x := Classical.arbitrary P.B.X
    refine ⟨x, ?_⟩
    change (W.V.pullback P.regular).monodromyOrbitRank x = (W.V.pullback P.regular).data.a (whole P.B.X)
    rw [← W.V.restrictedMonodromyRank_eq P.regular P.image_of_whole x, hm, hw.at_point z,
      (W.V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, ha]
  refine ⟨P.B, U, by rw [P.dimension_of_whole]; omega, hU, ?_⟩
  refine (dense_preimage_piece P (fun _ hx => hx.1) hc).mono ?_
  rintro x ⟨_, Z, hZ, _, T, htC, htZ, hx, ht⟩
  obtain ⟨R, he, hxR⟩ := lift_on_piece P htC hx
  refine mem_iUnion₂.mpr ⟨R, ⟨le_whole _, ?_⟩, hxR⟩
  have hz := hZ.1.2
  have hu := W.V.domain_mono htZ
  change (W.V.pullback P.regular).data.e R < (W.V.pullback P.regular).data.e (whole P.B.X)
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim,
    (W.V.pullback_ranks P.regular B.smooth R).2, (W.V.pullback_ranks P.regular B.smooth _).2,
    ← CodimensionTest.dim_piece P R, he, P.image_of_whole, P.dimension_of_whole, ha]
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at hz
  omega

end
end ZilberPink.Coordinates.SliceGain

/-!
## Reducing dimension for a dense family of source defect drops

A represented system contracts a dense family of such members.
After another change of level a general section preserves the
generic and moving orbit ranks, and inherits dense defect drops.
-/

namespace ZilberPink.Coordinates.SliceGain
open Set RankSections WeightedVariation
noncomputable section

theorem smaller {B : ModelObj} (W : WeightedVariation B.M 0) (hW : W.V.OrbitFromMonodromy)
    (hd : Dense (locus {Z ∈ excessive (B := B) W.V (whole B.X) | 0 < sdim Z})) :
    ∃ (A : ModelObj) (V : WeightedVariation A.M 0), sdim (whole A.X) < sdim (whole B.X) ∧
      V.V.OrbitFromMonodromy ∧ Dense (locus (excessive (B := A) V.V (whole A.X))) := by
  obtain ⟨A, U, z, hA, hU, hz, hpos⟩ := exists_positive W hW hd
  obtain ⟨R, _, hR, hflat⟩ := contracted_test U hU hz hpos
  obtain ⟨C, T, y, hC, hT, hy, hc, j, hj⟩ := exists_contracted R hR hflat
  obtain ⟨D, V, hD, hV, hden⟩ := cut T hT hy hj hc
  exact ⟨D, V, hD.trans_eq (hC.trans hA), hV, hden⟩

end
end ZilberPink.Coordinates.SliceGain
