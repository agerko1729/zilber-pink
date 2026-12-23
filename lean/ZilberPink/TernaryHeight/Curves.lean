import ZilberPink.TernaryHeight.Criterion
import ZilberPink.ModularCurves.ComplexHeight
import ZilberPink.MatchSpinConclusion
import ZilberPink.FrozenPowerJoin

/-!
# Finiteness on the part of a complex curve satisfying a height bound
-/

/-!
## Scalar height on complex curves with elliptic matches

A countable family of matching systems gives a dominant correspondence
on a smooth piece of the curve. A multisection preserves its dimension.
The original scalar pulls back unchanged, and the elliptic orbit loss
there dominates the loss downstairs. Only finitely many points are missed.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Function Set WeightedVariation ModelObj AffineLine Legendre.Factors Legendre.DisjointCusp ConjugateCount
noncomputable section

variable {A : ModelObj} {Y : Subvariety A.X} {w : ℤ} {V : WeightedVariation A.M w}
    {I : Type*} [Countable I] (B : I → ModelObj) (U : ∀ i, WeightedVariation (B i).M w)

private theorem match_on_multisection
    (hm : ∀ x ∈ (Y : Set A.X), ∃ i y, V.OrbitMatch (U i) x y) :
    ∃ (i : I) (D : ModelObj) (p : D.X → A.X) (q : D.X → (B i).X)
      (hp : D.M.RegularInCharts A.M p), D.M.RegularInCharts (B i).M q ∧
      hp.imageClosure (whole D.X) = Y ∧ sdim (whole D.X) = sdim Y ∧
      ∀ t, V.OrbitMatch (U i) (p t) (q t) := by
  obtain ⟨P⟩ := A.exists_smoothPiece Y
  let T := pullback P.regular V
  have hc : (⋃ i, T.matchedPoints (U i)) = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i, y, hy⟩ := hm (P.val t) (P.range_val.subset ⟨t, rfl⟩).2
    exact mem_iUnion.mpr ⟨i, y, hy⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsMeagre (P.B.M.value ⁻¹' T.matchedPoints (U i)) := by
    letI := P.B.M.locallyCompactSpace_points
    letI : Nonempty P.B.M.Points := Nonempty.map P.B.M.point inferInstance
    by_contra! h
    have ht := isMeagre_iUnion h
    rw [← preimage_iUnion, hc, preimage_univ] at ht
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty ht
  obtain ⟨C, f, g, hf, hg, hd, he⟩ := (T.nonmeagre_matches_iff_correspondence (U i)).mp hi
  obtain ⟨S⟩ := hf.exists_multisection hd
  have hr : DenseRange S.piece.val := dense_iff_closure_eq.mpr S.piece.closure_range
  have hs : DenseRange (f ∘ S.g) := hr.comp S.onto_finite.1.denseRange S.piece.regular.continuous
  have hdim : sdim (whole S.C.X) = sdim (whole S.piece.B.X) := by
    rw [← S.map.sdim_imageClosure_of_finite_fibers S.onto_finite.2,
      S.map.imageClosure_whole S.onto_finite.1.denseRange]
    rfl
  refine ⟨i, S.C, P.val ∘ (f ∘ S.g), g ∘ S.g, P.regular.comp (hf.comp S.regular),
    hg.comp S.regular, ?_, hdim.trans (S.piece.dimension_of_whole.trans P.dimension_of_whole),
    fun t => he (S.g t)⟩
  apply SetLike.coe_injective
  change closure ((P.val ∘ (f ∘ S.g)) '' univ) = _
  rw [image_univ, range_comp, ← P.closure_range]
  refine Subset.antisymm (closure_mono (image_subset_range _ _)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨x, rfl⟩
  exact image_closure_subset_closure_image P.regular.continuous ⟨x, hs x, rfl⟩

variable {Q : Finset ℂ} {g : A.X → Space Q}

/-- Both the matching model and its point may vary over the curve.
Only the value of the scalar is required to be algebraic. -/
theorem finite_scalar_of_matches (hd : sdim Y ≤ 1)
    (hu : ∀ i, FromElliptic (B := B i) (U i))
    (hm : ∀ x ∈ (Y : Set A.X), ∃ i y, V.OrbitMatch (U i) x y)
    (hg : A.M.RegularInCharts (model Q) g) (hn : ¬∃ v, ∀ x ∈ (Y : Set A.X), coord (g x) = v)
    (H : ℝ) (k : ℕ) :
    {x ∈ below V.V Y | polyHeight H k (coord (g x))}.Finite := by
  obtain ⟨i, D, p, q, hp, hq, he, hdim, hm'⟩ := match_on_multisection B U hm
  let T := pullback hp V
  let W := pullback hq (U i)
  obtain ⟨n, L, hL, hW⟩ := (hu i).pullback (A := D) hq
  have ha (t : D.X) : (T.plus W).V.pointOrbitRank t = W.V.pointOrbitRank t := hm' t
  have hj : (T.plus W).V.data.a (whole D.X) = W.V.data.a (whole D.X) :=
    (Variation.orbit_shift_of_points (fun t => sub_eq_zero.mpr (ha t)) _).trans (add_zero _)
  have ht : T.V.data.a (whole D.X) = V.V.data.a Y :=
    (V.V.pullback_ranks hp A.smooth _).2.trans (congrArg V.V.data.a he)
  have hn' : ¬∃ v, ∀ t ∈ (whole D.X : Set D.X), coord ((g ∘ p) t) = v := by
    rintro ⟨v, hv⟩
    letI := (model Q).t1
    let t := Classical.arbitrary D.X
    have hh : (Y : Set A.X) ⊆ g ⁻¹' {g (p t)} := by
      rw [← he]
      apply closure_minimal _ (isClosed_singleton.preimage hg.continuous)
      rintro _ ⟨s, hs, rfl⟩
      exact coord_injective ((hv s hs).trans (hv t (mem_univ _)).symm)
    exact hn ⟨_, fun y hy => congrArg coord (hh hy)⟩
  have hf := finite_scalar_below_complex (B := D) (hdim.le.trans hd) hL (hg.comp hp) hn' H k
  have ho := hp.finite_omitted_of_image_dim (whole D.X) (he ▸ hd)
  rw [he] at ho
  apply ((hf.image p).union ho).subset
  rintro x ⟨⟨hx, hb⟩, hh⟩
  by_cases h : x ∈ p '' (whole D.X : Set D.X)
  · obtain ⟨t, ht', rfl⟩ := h
    refine Or.inl ⟨t, ⟨⟨ht', ?_⟩, hh⟩, rfl⟩
    have h₁ := (MovingField.left T W).increment D.smooth (le_whole (ZilberPink.point t))
    have h₂ := hW.increment D.smooth (le_whole (ZilberPink.point t))
    rw [Variation.domain_point, Variation.domain_point, ha t, hj, ht] at h₁
    rw [Variation.domain_point, Variation.domain_point] at h₂
    change T.V.pointOrbitRank t < V.V.data.a Y - sdim Y at hb
    change (ellipticSum hL).V.pointOrbitRank t < (ellipticSum hL).V.data.a (whole D.X) - sdim (whole D.X)
    unfold W at h₁
    omega
  exact Or.inr ⟨hx, h⟩

private theorem from_endStandard : FromElliptic (B := line) endStandard :=
  FromElliptic.of_single (W := Legendre.usual.variation) ⟨rfl, Equiv.refl _, rfl⟩
    standard.V.representation_endomorphisms

variable (hd : sdim Y ≤ 1) (hg : A.M.RegularInCharts (model Q) g)
    (hn : ¬∃ v, ∀ x ∈ (Y : Set A.X), coord (g x) = v) (H : ℝ) (k : ℕ)

include hd hg hn in
/-- The weight-one input need only decompose on individual fibers of the curve. -/
theorem finite_scalar_of_decompositions {T : WeightedVariation A.M 1}
    (hm : ∀ x ∈ (Y : Set A.X), ∃ (n : ℕ) (u : Fin n → ℂ), Nonempty (Decomposition T.V.label (T.V.H x x) u)) :
    {x ∈ below T.V Y | polyHeight H k (coord (g x))}.Finite := by
  have he : FromElliptic (B := line) standard :=
    FromElliptic.of_single (W := Legendre.usual.variation) ⟨rfl, Equiv.refl _, rfl⟩
      (Variation.LocalHodgeRepresentation.refl _)
  apply finite_scalar_of_matches (origin.power line) (origin.joint line standard) hd
    (fun n => FromElliptic.joint standard n he) _ hg hn H k
  intro x hx
  obtain ⟨n, _, ⟨h⟩⟩ := hm x hx
  exact ⟨n, h.exists_orbitMatch (V := T) (x := x)⟩

include hd hg hn in
theorem finite_scalar_of_elliptic_fibers {T : WeightedVariation A.M 0}
    (hm : ∀ x ∈ (Y : Set A.X), EllipticFiber T x) :
    {x ∈ below T.V Y | polyHeight H k (coord (g x))}.Finite := by
  apply finite_scalar_of_matches (origin.power line) (origin.joint line endStandard) hd
    (fun n => FromElliptic.joint endStandard n from_endStandard) _ hg hn H k
  intro x hx
  obtain ⟨n, _, he⟩ := (hm x hx).shortMatch
  exact ⟨n, he⟩

/-! ## Fixed factors and moving adjoints -/

private theorem match_withFrozen {D : ModelObj} {W : WeightedVariation D.M w}
    (hm : ∀ x ∈ (Y : Set A.X), ∃ n y, V.OrbitMatch (origin.joint D W n) x y)
    (L : List A.X) (hL : ∀ x ∈ L, x ∈ (Y : Set A.X)) :
    ∀ x ∈ (Y : Set A.X), ∃ n y, (V.withFrozen L).OrbitMatch (origin.joint D W n) x y := by
  have hf (x : A.X) (hx : x ∈ (Y : Set A.X)) : ShortPower.Matches (V.freeze x) W := fun _ => hm x hx
  have hl : ShortPower.Matches (V.frozenList L) W := by
    induction L with
    | nil =>
      intro t
      refine ⟨0, Classical.arbitrary _, ?_⟩
      change ((empty A.M w).plus (empty A.M w)).V.pointOrbitRank t = (empty A.M w).V.pointOrbitRank t
      rw [plus_empty]
    | cons x L ih => exact (hf x (hL x (.head L))).plus (ih (fun y hy => hL y (.tail x hy)))
  exact fun x hx => (hf x hx).plus hl x

variable {r : ℕ} {S : Variation A.M r} {z : A.X} {D : S.MonodromySplit A.smooth z}

include hd hg hn in
/-- Finite samples of the moving adjoint on the curve account for the
fixed summand. No fullness hypothesis is needed on the original system. -/
theorem finite_scalar_of_moving_matches {E : ModelObj} {W : WeightedVariation E.M 0}
    (he : FromElliptic W)
    (hm : ∀ x ∈ (Y : Set A.X), ∃ n y, D.moving.weighted.OrbitMatch (origin.joint E W n) x y) :
    {x ∈ below S Y | polyHeight H k (coord (g x))}.Finite := by
  obtain ⟨L, hL, _, hl⟩ := D.exists_samples_on (Y : Set A.X)
  apply (finite_scalar_of_matches (origin.power E) (origin.joint E W) hd
    (fun n => FromElliptic.joint W n he) (match_withFrozen hm L hL) hg hn H k).subset
  rintro x ⟨⟨hx, hb⟩, hh⟩
  refine ⟨⟨hx, ?_⟩, hh⟩
  have hi := hl x hx Y hx
  rw [Variation.source_defect_sdim] at hb ⊢
  omega

include hd hg hn in
theorem finite_scalar_of_moving_fibers
    (hm : ∀ x ∈ (Y : Set A.X), EllipticFiber (A := A) D.moving.weighted x) :
    {x ∈ below S Y | polyHeight H k (coord (g x))}.Finite := by
  apply finite_scalar_of_moving_matches (D := D) hd hg hn H k from_endStandard
  intro x hx
  obtain ⟨n, _, he⟩ := (hm x hx).shortMatch
  exact ⟨n, he⟩

open Fuchsian.SpinSquare.Dimension

include hd hg hn in
/-- Monodromy may permute the isotropic ternary ideals. There is no
bound on their number or on the generic orbit dimension. -/
theorem finite_scalar_of_ternary (h : TernaryIdeals D) (hi : NullIdeals D) :
    {x ∈ below S Y | polyHeight H k (coord (g x))}.Finite :=
  finite_scalar_of_moving_fibers (D := D) hd hg hn H k (fun x _ => (h.splitFiber hi x).elliptic)

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Polynomial point height on complex curves with elliptic matches

Use a coordinate of largest degree in one projective chart. If it
is constant on the curve, the height bound is constant as well, so
any nonconstant coordinate suffices. This keeps the point height
and degree in the original projective embedding.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Set ConjugateCount ModelObj Legendre.DisjointCusp Legendre.Factors
open private degree_le_pow from ZilberPink.ModularCurves.ComplexHeight
noncomputable section

variable {A : ModelObj} {Y : Subvariety A.X}

private theorem finite_chart {j : Fin A.n} (hj : ∀ x, A.M.rep x j ≠ 0) (E : Set A.X)
    (hs : ∀ i, (¬∃ v, ∀ x, A.M.chart j x i = v) → ∀ H k, {x ∈ E | polyHeight H k (A.M.chart j x i)}.Finite)
    (H : ℝ) (k : ℕ) :
    {x ∈ E | coordinateHeights (A.M.chart j x) (H*(coordinateDegree (A.M.chart j x):ℝ)^k)}.Finite := by
  classical
  rcases subsingleton_or_nontrivial A.X with h | h
  · letI := h
    exact Set.toFinite _
  letI := h
  let f := A.M.chart j
  obtain ⟨a, b, hab⟩ := exists_pair_ne A.X
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (show f a ≠ f b from fun e => hab (A.M.eq_of_chart_eq (hj a) (hj b) e))
  have hn : ¬∃ v, ∀ x, f x l = v := fun ⟨_, hv⟩ => hl ((hv a).trans (hv b).symm)
  let d := fun x i => (minpoly ℚ (f x i)).natDegree
  let C := Module.finrank ℚ Precision.Gaussian.field
  let M := |H| * (C:ℝ)^(A.n*k)
  have ht (i : Fin A.n) : {x ∈ E | coordinateHeights (f x) (M*(d x i:ℝ)^(A.n*k))}.Finite := by
    by_cases hc : ∃ v, ∀ x, f x i = v
    · obtain ⟨v, hv⟩ := hc
      apply (hs l hn (M*((minpoly ℚ v).natDegree:ℝ)^(A.n*k)) 0).subset
      rintro x ⟨hx, hh⟩
      refine ⟨hx, ?_⟩
      simpa only [polyHeight, pow_zero, mul_one, d, hv x] using hh l
    exact (hs i hc M (A.n*k)).subset (fun x hx => ⟨hx.1, hx.2 i⟩)
  apply (finite_iUnion ht).subset
  rintro x ⟨hx, hh⟩
  letI : Nonempty (Fin A.n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (d x)
  have hb : coordinateDegree (f x) ≤ (C*d x i)^A.n := degree_le_pow ((Nat.zero_le _).trans_lt j.isLt) hh hi
  have h' : H*(coordinateDegree (f x):ℝ)^k ≤ M*(d x i:ℝ)^(A.n*k) := calc
    _ ≤ |H| * (((C*d x i)^A.n:ℕ):ℝ)^k :=
      mul_le_mul (le_abs_self H) (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hb) _) (by positivity) (abs_nonneg _)
    _ = _ := by unfold M; rw [Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow, mul_assoc]
  exact mem_iUnion.mpr ⟨i, hx, fun z => ⟨(hh z).1, (hh z).2.mono h'⟩⟩

theorem finite_projective_of_matches {w : ℤ} {V : WeightedVariation A.M w}
    {I : Type*} [Countable I] (B : I → ModelObj) (U : ∀ i, WeightedVariation (B i).M w)
    (hd : sdim Y ≤ 1) (hu : ∀ i, FromElliptic (B := B i) (U i))
    (hm : ∀ x ∈ (Y : Set A.X), ∃ i y, V.OrbitMatch (U i) x y) (H : ℝ) (k : ℕ) :
    {x ∈ below V.V Y | ProjectiveHeightAtMost A x (H*(projectiveDegree A x:ℝ)^k)}.Finite := by
  obtain ⟨x, hx, hy⟩ := A.M.exists_goodCoordinates Y
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (A.M.nonzero x)
  let G := A.M.goodCoordinates Y (Order.height Y).toNat ∩ {x | A.M.rep x j ≠ 0}
  have ho : IsOpen G := (A.M.isOpen_goodCoordinates _ _).inter (A.M.isOpen_chartDomain j)
  have he : (G ∩ (Y : Set A.X)).Nonempty := ⟨x, ⟨hx, hj⟩, hy⟩
  haveI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho he)
  let D : ModelObj := ⟨_, A.n, A.M.onOpenClosed ho Y.isClosed,
    (A.M.smooth_on_goodCoordinates ho (fun _ h => h.1.1)).smooth⟩
  let P : SmoothPiece A Y := ⟨D, Subtype.val, (A.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    Topology.IsEmbedding.subtypeVal, G, ho, Subtype.range_val⟩
  let T := WeightedVariation.pullback P.regular V
  have hj' (t : P.B.X) : P.B.M.rep t j ≠ 0 := t.property.1.2
  have hs (i : Fin P.B.n) (hn : ¬∃ v, ∀ t, P.B.M.chart j t i = v) (H' : ℝ) (k' : ℕ) :
      {t ∈ below T.V (whole P.B.X) | polyHeight H' k' (P.B.M.chart j t i)}.Finite := by
    apply finite_scalar_of_matches (V := T) B U (P.dimension_of_whole.le.trans hd) hu
      (fun t _ => hm (P.val t) t.property.2) (CodimensionTest.regular_coord hj' i) _ H' k'
    rintro ⟨v, hv⟩
    exact hn ⟨v, fun t => hv t (mem_univ _)⟩
  have hf := finite_chart (A := P.B) hj' (below T.V (whole P.B.X)) hs H k
  have hc := P.regular.finite_omitted_of_image_dim (whole P.B.X) (by rwa [P.image_of_whole])
  rw [P.image_of_whole] at hc
  apply ((hf.image P.val).union hc).subset
  rintro y ⟨⟨hy', ht⟩, hh⟩
  by_cases h : y ∈ P.val '' (whole P.B.X : Set P.B.X)
  · obtain ⟨t, ht', rfl⟩ := h
    rw [projectiveDegree_eq_chart _ (show A.M.rep (P.val t) j ≠ 0 from hj' t)] at hh
    refine Or.inl ⟨t, ⟨⟨ht', ?_⟩, hh.coordinates j⟩, rfl⟩
    change V.V.pointOrbitRank (P.val t) < (V.V.pullback P.regular).data.e _
    rwa [P.defect_on_piece, P.image_of_whole]
  exact Or.inr ⟨hy', h⟩

variable {r : ℕ} {S : Variation A.M r} {z : A.X} {D : S.MonodromySplit A.smooth z}

theorem finite_projective_of_moving_fibers (hd : sdim Y ≤ 1)
    (hm : ∀ x ∈ (Y : Set A.X), EllipticFiber (A := A) D.moving.weighted x) (H : ℝ) (k : ℕ) :
    {x ∈ below S Y | ProjectiveHeightAtMost A x (H*(projectiveDegree A x:ℝ)^k)}.Finite := by
  obtain ⟨L, hL, _, hl⟩ := D.exists_samples_on (Y : Set A.X)
  have he (x : A.X) (hx : x ∈ (Y : Set A.X)) :
      ∃ n y, D.moving.weighted.OrbitMatch (origin.joint line endStandard n) x y := by
    obtain ⟨n, _, hy⟩ := (hm x hx).shortMatch
    exact ⟨n, hy⟩
  apply (finite_projective_of_matches (origin.power line) (origin.joint line endStandard) hd
    (fun n => FromElliptic.joint endStandard n from_endStandard) (match_withFrozen he L hL) H k).subset
  rintro x ⟨⟨hx, hb⟩, hh⟩
  refine ⟨⟨hx, ?_⟩, hh⟩
  have hi := hl x hx Y hx
  rw [Variation.source_defect_sdim] at hb ⊢
  omega

open Fuchsian.SpinSquare.Dimension

/-- The original variation may have fixed factors. Its ternary ideals may be permuted. -/
theorem finite_projective_of_ternary (hd : sdim Y ≤ 1) (h : TernaryIdeals D) (hi : NullIdeals D)
    (H : ℝ) (k : ℕ) :
    {x ∈ below S Y | ProjectiveHeightAtMost A x (H*(projectiveDegree A x:ℝ)^k)}.Finite :=
  finite_projective_of_moving_fibers (D := D) hd (fun x _ => (h.splitFiber hi x).elliptic) H k

/-- On a curve base the conclusion also holds on the numerical atypical locus. -/
theorem finite_numerical_of_ternary (hd : sdim (whole A.X) ≤ 1) (h : TernaryIdeals D) (hi : NullIdeals D)
    (H : ℝ) (k : ℕ) :
    {x ∈ locus S.data.numerical | ProjectiveHeightAtMost A x (H*(projectiveDegree A x:ℝ)^k)}.Finite := by
  rw [S.locus_numerical_curve hd (A.smooth.2.analyticCover A.M.classicallyConnected)]
  apply (finite_projective_of_ternary hd h hi H k).subset
  rintro x ⟨hx, hh⟩
  refine ⟨⟨mem_univ _, ?_⟩, hh⟩
  change S.pointOrbitRank x + 2 ≤ S.data.a (whole A.X) at hx
  change S.pointOrbitRank x < S.data.a (whole A.X) - sdim (whole A.X)
  omega

end
end ZilberPink.Coordinates.TernaryHeight
