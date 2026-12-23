import ZilberPink.ParallelTail
import ZilberPink.TernaryHeight.Projector
import ZilberPink.RationalAdvanceEstimate

/-!
# Lifting arithmetic subvarieties through a dominant correspondence
-/

/-!
## Lifting chart bounds through a dominant correspondence

Only a dense subset of the input needs to lift. Over a stable
base the closure of the omitted locus is arithmetic. Induction
on its components makes local bounds uniform.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set MvPolynomial Precision ProjectiveModel TopologicalSpace
noncomputable section

private theorem lift_of_dense {A B : ModelObj} {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f) {C : Set B.X} (hc : IsClosed C)
    {Y : Subvariety A.X} (hd : (Y : Set A.X) ⊆ closure ((Y : Set A.X) ∩ f '' C)) :
    ∃ W ∈ inside C, hf.imageClosure W = Y := by
  letI := B.M.noetherian
  letI := B.M.t1
  let D := C ∩ f ⁻¹' (Y : Set A.X)
  have hD : IsClosed D := hc.inter (Y.isClosed.preimage hf.continuous)
  let S := maximalMembers (inside D)
  letI : Finite S := (finite_maximalMembers_inside hD).to_subtype
  let L := fun W : S => (hf.imageClosure W.val : Set A.X)
  have hcl (W : S) : IsClosed (L W) := (hf.imageClosure W.val).isClosed
  have hcov : (Y : Set A.X) ∩ f '' C ⊆ ⋃ W, L W := by
    rintro x ⟨hx, z, hz, rfl⟩
    have h : ZilberPink.point z ∈ inside D := singleton_subset_iff.mpr ⟨hz, hx⟩
    obtain ⟨W, hW, he⟩ := exists_maximal_inside hD h
    exact mem_iUnion.mpr ⟨⟨W, hW⟩, subset_closure ⟨z, he rfl, rfl⟩⟩
  have hsub := hd.trans (closure_minimal hcov (isClosed_iUnion_of_finite hcl))
  obtain ⟨W, hw⟩ := Cover.one_member Y.isIrreducible L hcl (fun _ hx => mem_iUnion.mp (hsub hx))
  exact ⟨W.val, W.property.1.trans inter_subset_left,
    le_antisymm (closure_minimal (image_subset_iff.mpr (W.property.1.trans inter_subset_right)) Y.isClosed) hw⟩

private theorem bounded_equations (T : ModelObj) {C : Set T.X}
    (ha : Chow.DefinedOverAlgebraics T.M.chow C) :
    ∃ (b : ℕ) (E : Finset (MvPolynomial (Fin T.n) ℂ)),
      (∀ p ∈ E, p ∈ tests (Fin T.n) b) ∧
      ∀ j x, T.M.rep x j ≠ 0 → (x ∈ T.M.chartCut j E ↔ x ∈ C) := by
  obtain ⟨E, hE, heq⟩ := ha
  change Finset (MvPolynomial (Fin T.n) ℂ) at E
  choose k hk using fun p : E => (exists_test_iff p.val).mpr (hE _ p.property).2
  obtain ⟨b, hb⟩ := Finite.exists_le k
  refine ⟨b, E, fun p hp => tests_mono _ (hb ⟨p, hp⟩) (hk ⟨p, hp⟩), fun j x hx => ?_⟩
  have he (p) (hp : p ∈ E) : eval (T.M.chart j x) p = 0 ↔ eval (T.M.rep x) p = 0 := by
    obtain ⟨d, hd⟩ := (hE p hp).1
    exact T.M.chart_zero_homogeneous hd hx
  rw [heq]
  exact ⟨fun h => ⟨mem_univ _, fun p hp => (he p hp).mp (h hx p hp)⟩,
    fun h _ p hp => (he p hp).mpr (h.2 p hp)⟩

variable (A B : ModelObj) {C : Set (A.product B).X}
    (hc : IsClosed C) (ha : Chow.DefinedOverAlgebraics (A.product B).M.chow C)

include hc ha in
/-- One chart cost suffices on every component whose intersection
with the image of the relation is dense. -/
theorem lift_chartBounded_dense :
    ∃ b : ℕ, ∀ k Y, Y ∈ A.M.chartBounded k →
      (Y : Set A.X) ⊆ closure ((Y : Set A.X) ∩ Product.fst '' C) →
      ∃ Z ∈ (A.product B).M.chartBounded (max k b),
        (Z : Set (A.product B).X) ⊆ C ∧ (A.M.regular_fst B.M).imageClosure Z = Y := by
  classical
  let T := A.product B
  let π : T.X → A.X := Product.fst
  have hf : T.M.RegularInCharts A.M π := A.M.regular_fst B.M
  letI := T.M.noetherian
  obtain ⟨b, E, hE, he⟩ := bounded_equations T ha
  refine ⟨b, ?_⟩
  rintro k Y ⟨i, F, ⟨x, hx, hi⟩, hF, hY⟩ hdense
  obtain ⟨W, hW, hw⟩ := lift_of_dense (A := A) (B := T) hf hc hdense
  obtain ⟨z, hz, hiz⟩ : ∃ z ∈ (W : Set T.X), A.M.rep (π z) i ≠ 0 := by
    by_contra! h
    have hd : IsClosed {u | A.M.rep u i = 0} := by simpa using A.M.isClosed_chart_equation i 1
    have hu : (hf.imageClosure W : Set A.X) ⊆ {u | A.M.rep u i = 0} :=
      closure_minimal (image_subset_iff.mpr h) hd
    rw [hw] at hu
    exact hi (hu hx)
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero z.snd)
  let u : Fin T.n := Segre.index i j
  have hzu : T.M.rep z u ≠ 0 := (A.M.segre_nonzero_iff B.M).mpr ⟨hiz, hj⟩
  let e : Fin A.n ↪ Fin T.n :=
    ⟨fun a => Segre.index a j, fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩
  let G := E ∪ F.image (rename e)
  have hG : ∀ p ∈ G, p ∈ tests (Fin T.n) (max k b) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact tests_mono _ (le_max_right ..) (hE p h)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact tests_mono _ (le_max_left ..) (Locus.tests_rename e (hF q hq))
  let D := C ∩ π ⁻¹' A.M.chartCut i F
  have hD : IsClosed D := hc.inter ((A.M.isClosed_chartCut i F).preimage hf.continuous)
  have hcut (v : T.X) (hv : T.M.rep v u ≠ 0) : v ∈ T.M.chartCut u G ↔ v ∈ D := by
    obtain ⟨h₁, h₂⟩ := (A.M.segre_nonzero_iff B.M).mp hv
    have hcol : T.M.chart u v ∘ e = A.M.chart i (π v) := A.M.segre_chart_col B.M h₂
    have hval (p : MvPolynomial (Fin A.n) ℂ) :
        eval (T.M.chart u v) (rename e p) = eval (A.M.chart i (π v)) p := by
      rw [eval_rename, hcol]
    constructor
    · intro h
      exact ⟨(he u v hv).mp (fun _ p hp => h hv p (Finset.mem_union_left _ hp)),
        fun _ p hp => (hval p).symm.trans (h hv _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))⟩
    rintro ⟨hC, hA⟩ _ p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (he u v hv).mpr hC hv p h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact (hval q).trans (hA h₁ q hq)
  have hsmall : W ∈ inside (T.M.chartCut u G) := by
    intro v hv hu
    have hv' : π v ∈ (hf.imageClosure W : Set A.X) := subset_closure ⟨v, hv, rfl⟩
    rw [hw] at hv'
    exact (hcut v hu).mpr ⟨hW hv, hY.1 hv'⟩ hu
  obtain ⟨Z, hZ, hle⟩ := exists_maximal_inside (T.M.isClosed_chartCut u G) hsmall
  have hsub : (Z : Set T.X) ⊆ D := by
    let H := {v | T.M.rep v u = 0}
    have hH : IsClosed H := by simpa [H] using T.M.isClosed_chart_equation u 1
    have ht : (Z : Set T.X) ⊆ H ∪ D := by
      intro v hv
      by_cases h : T.M.rep v u = 0
      · exact Or.inl h
      exact Or.inr ((hcut v h).mp (hZ.1 hv))
    exact (isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 H D hH hD ht).resolve_left
      (fun h => hzu (h (hle hz)))
  have him : hf.imageClosure Z ∈ inside (A.M.chartCut i F) :=
    closure_minimal (image_subset_iff.mpr (hsub.trans inter_subset_right)) (A.M.isClosed_chartCut i F)
  have hdom : Y ≤ hf.imageClosure Z := by
    rw [← hw]
    exact closure_mono (image_mono hle)
  refine ⟨Z, ⟨u, G, ⟨z, hle hz, hzu⟩, hG, hZ⟩, hsub.trans inter_subset_left, ?_⟩
  exact (eq_of_le_of_not_lt hdom (hY.2 _ him)).symm

/-- A bound monotone in its parameter can be verified on the
subvarieties meeting the image of one correspondence densely,
chosen separately for each arithmetic input. -/
theorem uniform_of_dense_images (hA : A.M.StableOverAlgebraics)
    (F : ℕ → Subvariety A.X → Prop) (hm : ∀ V, Monotone (fun n => F n V))
    (h : ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      ∃ B : ModelObj, B.M.StableOverAlgebraics ∧ ∃ C : Subvariety (A.product B).X,
        Chow.DefinedOverAlgebraics (A.product B).M.chow (C : Set (A.product B).X) ∧
        (A.M.regular_fst B.M).imageClosure C = Y ∧
        ∃ n, ∀ V ≤ Y, Chow.DefinedOverAlgebraics A.M.chow (V : Set A.X) →
          (V : Set A.X) ⊆ closure ((V : Set A.X) ∩ Product.fst '' (C : Set (A.product B).X)) → F n V) :
    ∃ n, ∀ V : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (V : Set A.X) → F n V := by
  classical
  letI := A.M.noetherian
  letI : WellFoundedLT (Subvariety A.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety A.X => (⟨Z, Z.isClosed⟩ : Closeds A.X))
      (fun _ _ ht => ht)
  suffices ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      ∃ n, ∀ V ≤ Y, Chow.DefinedOverAlgebraics A.M.chow (V : Set A.X) → F n V by
    obtain ⟨n, hn⟩ := this (whole A.X) A.M.definedOverAlgebraics_univ
    exact ⟨n, fun V => hn V (le_whole V)⟩
  intro Y
  induction Y using (wellFounded_lt (α := Subvariety A.X)).induction with
  | h Y ih =>
    intro hY
    obtain ⟨B, hB, C, hC, he, n, hn⟩ := h Y hY
    let π : (A.product B).X → A.X := Product.fst
    let E := π '' (C : Set (A.product B).X)
    let D := closure ((Y : Set A.X) \ E)
    have hd : IsClosed D := isClosed_closure
    have har : Chow.DefinedOverAlgebraics A.M.chow D := by
      have hP : (A.product B).M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M hA hB
      apply (hA.definedOverAlgebraics_iff_invariant hd).mpr
      intro σ
      have hπ : hA.act σ ∘ π = π ∘ hP.act σ :=
        funext fun z => (congrArg Product.fst (A.M.act_segre B.M hA hB σ z)).symm
      have hE : hA.act σ '' E = E := by
        unfold E
        rw [← image_comp, hπ, image_comp, hP.image_eq_of_definedOverAlgebraics hC σ]
      unfold D
      rw [(hA.act σ).image_closure, image_diff (hA.act σ).injective,
        hA.image_eq_of_definedOverAlgebraics hY σ, hE]
    obtain ⟨U, ho, hu, hsub⟩ := (A.M.regular_fst B.M).exists_open_in_image C
    rw [he] at hu hsub
    obtain ⟨x, hx, hux⟩ := hu
    have hproper : D ⊆ (Y : Set A.X) \ U :=
      closure_minimal (fun _ ht => ⟨ht.1, fun hu => ht.2 (hsub ⟨ht.1, hu⟩)⟩) (Y.isClosed.sdiff ho)
    let S := maximalMembers (inside D)
    letI : Finite S := (finite_maximalMembers_inside hd).to_subtype
    have hlt (W : S) : W.val < Y :=
      lt_of_le_of_ne ((W.property.1.trans hproper).trans diff_subset)
        (fun e => (hproper (W.property.1 (e.symm ▸ hx))).2 hux)
    choose k hk using fun W : S => ih W.val (hlt W) (hA.component_defined hd har W.property)
    obtain ⟨b, hb⟩ := Finite.exists_le k
    refine ⟨max n b, fun V hV hv => ?_⟩
    by_cases hD : (V : Set A.X) ⊆ D
    · obtain ⟨W, hW, hle⟩ := exists_maximal_inside hd hD
      exact hm V ((hb ⟨W, hW⟩).trans (le_max_right ..)) (hk ⟨W, hW⟩ V hle hv)
    apply hm V (le_max_left ..)
    apply hn V hV hv
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hD
    refine (subset_closure_inter_of_isPreirreducible_of_isOpen V.isIrreducible.2
      hd.isOpen_compl ⟨z, hz, hz'⟩).trans (closure_mono ?_)
    rintro t ⟨ht, ht'⟩
    exact ⟨ht, by_contra fun h => ht' (subset_closure ⟨hV ht, h⟩)⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Transferring height comparison through an arithmetic correspondence
-/

namespace ZilberPink.Coordinates.TernaryHeight
open RationalAdvance
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {W : Variation B.M r}

/-- A fixed arithmetic locus with a common
clearing integer for Hodge isomorphisms in both directions. -/
structure MatchedLocus (V : Variation A.M r) (W : Variation B.M r) where
  weight : V.weight = W.weight
  bound : ℕ
  positive : 0 < bound
  locus : Set (A.product B).X
  closed : IsClosed locus
  defined : Chow.DefinedOverAlgebraics (A.product B).M.chow locus
  compares : ∀ z ∈ locus, ∃ e : RationalChange r, e.Cleared bound ∧
    e.TorusMatch V.weight V.label (V.H z.fst z.fst) W.weight W.label (W.H z.snd z.snd)

variable (R : MatchedLocus (A := A) (B := B) V W)

theorem MatchedLocus.transfer {Z : Subvariety (A.product B).X}
    (hZ : (Z : Set (A.product B).X) ⊆ R.locus) :
    lieDenominator V ((A.M.regular_fst B.M).imageClosure Z) ≤
      R.bound^4 * lieDenominator (B := A.product B) (W.pullback (A.M.regular_snd B.M)) Z := by
  let f := A.M.regular_fst B.M
  let U : Variation (A.product B).M r := V.pullback f
  let T : Variation (A.product B).M r := W.pullback (A.M.regular_snd B.M)
  have eqn (z : (A.product B).X) (hz : z ∈ (Z : Set _)) : U.dimPointLie z = T.dimPointLie z := by
    obtain ⟨_, _, he⟩ := R.compares _ (hZ hz)
    exact he.finrank_eq R.weight (V.polarized _ _ (V.covers _)).basis (W.polarized _ _ (W.covers _)).basis
  obtain ⟨z, hz, hm⟩ := (U.group_isGreatest Z).1
  change U.dimPointLie z = U.data.g Z at hm
  have ht : T.dimPointLie z = T.data.g Z := by
    refine le_antisymm ((T.group_isGreatest Z).2 ⟨z, hz, rfl⟩) ?_
    obtain ⟨v, hv, hk⟩ := (T.group_isGreatest Z).1
    change T.dimPointLie v = T.data.g Z at hk
    rw [← hk, ← eqn v hv, ← eqn z hz, hm]
    exact (U.group_isGreatest Z).2 ⟨v, hv, rfl⟩
  have hx : z.fst ∈ (f.imageClosure Z : Set _) := subset_closure ⟨z, hz, rfl⟩
  have hg : V.dimPointLie z.fst = V.data.g (f.imageClosure Z) :=
    hm.trans (V.pullback_ranks f A.smooth Z).1
  obtain ⟨e, hc, he⟩ := R.compares _ (hZ hz)
  exact denominator_of_match (A := A.product B) (B := A) T V hz ht hx hg he.inv R.weight.symm hc.inv R.positive

include R in
theorem MatchedLocus.exponent (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (hW : (W.pullback (A.M.regular_snd B.M)).HasHeightComparison) :
    ∃ N, ∀ Y : Subvariety A.X, Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) →
      (Y : Set A.X) ⊆ closure ((Y : Set A.X) ∩ ProjectiveModel.Product.fst '' R.locus) →
        lieDenominator V Y ≤ (2 + A.M.chartCost Y)^N := by
  have hc : (A.product B).M.StableOverAlgebraics := A.M.stableOverAlgebraics_segre B.M ha hb
  obtain ⟨N, hN⟩ := (heightComparison_iff (B := A.product B) _ hc).mp hW
  obtain ⟨c, h⟩ := lift_chartBounded_dense A B R.closed R.defined
  refine ⟨R.bound * 4 + (2+c)*N, fun Y hY hD => ?_⟩
  let k := A.M.chartCost Y
  obtain ⟨Z, hZ, hi, he⟩ := h k Y ((A.M.chartCost_le_iff hY _).mp le_rfl) hD
  have hd := hc.defined_of_chartBounded hZ
  have hk := ((A.product B).M.chartCost_le_iff hd _).mpr hZ
  have ht := R.transfer hi
  rw [he] at ht
  let a := 2+k
  have ha' : 2 ≤ a := by dsimp only [a]; omega
  have hconst (t : ℕ) : t ≤ a^t := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha' t)
  have hl : 2 + (A.product B).M.chartCost Z ≤ a^(2+c) := by
    have hh : a ≤ a^(2+c) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < a) (by omega : 1 ≤ 2+c)
    have hu := hconst (2+c)
    omega
  refine ht.trans ((Nat.mul_le_mul_left _ (hN Z hd)).trans ?_)
  rw [pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (hconst _) _) (Nat.pow_le_pow_left hl _)

end
end ZilberPink.Coordinates.TernaryHeight
