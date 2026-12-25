import ZilberPink.ABATorus
import ZilberPink.ArithmeticSamplesMoving
import ZilberPink.BKUMain
import ZilberPink.FrozenOneOptima
import ZilberPink.GlobalCounts.Criterion
import ZilberPink.Isolation.Atypical
import ZilberPink.OrbitLoss.Defect
import ZilberPink.PeriodBounds.Coordinates
import ZilberPink.PeriodExcessPiece
import ZilberPink.RationalPowerFixed

/-!
# Optimal point tests on whole smooth bases

An optimal singleton forces full period dimension on its input.
On a smooth dense open, every subvariety has full period dimension.
The remaining points are optimal on smaller inputs, giving induction
on source dimension across all bases.
-/

namespace ZilberPink.Coordinates.BKU

open Set RankSections
open private finite_zero from ZilberPink.Isolation.Atypical
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (Y : Subvariety B.X)

private theorem full_piece (hp : V.data.p Y = sdim Y) :
    ∃ P : SmoothPiece B Y, ∀ Z, (V.pullback P.regular).data.p Z = sdim Z := by
  obtain ⟨G,hG,hn,hb⟩ := V.exists_relative_open_fiber_bound Y
  let H := B.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen H := B.M.isOpen_goodCoordinates _ _
  have he : ((G ∩ H) ∩ (Y : Set B.X)).Nonempty := by
    rw [inter_comm]
    exact Y.isIrreducible.2 _ _ hG ho hn (inter_comm _ _ ▸ B.M.exists_goodCoordinates Y)
  let F : HorizontalDimension.Patch B Y := ⟨G ∩ H,hG.inter ho,he,fun _ hx => hx.1.2⟩
  let P := F.piece
  refine ⟨P,fun Z => ?_⟩
  let T := P.regular.imageClosure Z
  have hT : T ≤ Y := closure_minimal
    (fun _ h => (P.range_val.subset (image_subset_range _ _ h)).2) Y.isClosed
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  have ht := hb T hT ⟨P.val x,subset_closure (mem_image_of_mem _ hx),(P.range_val.subset (mem_range_self x)).1.1⟩
  rw [hp,sub_self] at ht
  rw [V.pullback_period P.regular B.smooth,←P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn]
  exact le_antisymm (V.period_le_sdim T) (sub_nonpos.mp ht)

private theorem finite_on_piece (P : SmoothPiece B Y)
    (h : (optimalPoints (V.pullback P.regular) (whole P.B.X)).Finite) :
    (optimalPoints V Y ∩ P.U).Finite := by
  apply (h.image P.val).subset
  rintro x ⟨hx,hu⟩
  obtain ⟨z,rfl⟩ := P.range_val.symm.subset ⟨hu,hx.1 rfl⟩
  refine ⟨z,⟨le_whole _,fun Z _ hlt => ?_⟩,rfl⟩
  let T := P.regular.imageClosure Z
  have hT : T ≤ Y := closure_minimal
    (fun _ h => (P.range_val.subset (image_subset_range _ _ h)).2) Y.isClosed
  have hl : point (P.val z) ≤ T := singleton_subset_iff.mpr
    (subset_closure (mem_image_of_mem P.val (hlt.le rfl)))
  have hd : sdim (point (P.val z)) < sdim T := by
    rw [B.point_dim,←P.B.point_dim z,show sdim T = sdim Z from
      P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn]
    exact sdim_strictMono P.B.smooth.1 hlt
  have ht := hx.2 T hT (lt_of_le_of_ne hl (ne_of_apply_ne sdim hd.ne))
  rw [P.defect_on_piece V Z, Variation.source_defect_point]
  rw [Variation.source_defect_point] at ht
  exact ht

private theorem finite_off_piece (P : SmoothPiece B Y)
    (h : ∀ Z < Y, (optimalPoints V Z).Finite) : (optimalPoints V Y \ P.U).Finite := by
  letI := B.M.noetherian
  let D := (Y : Set B.X) ∩ P.Uᶜ
  have hc : IsClosed D := Y.isClosed.inter P.isOpen.isClosed_compl
  have hl (Z : Subvariety B.X) (hz : Z ∈ inside D) : Z < Y := by
    obtain ⟨x,hu,hx⟩ := P.nonempty
    exact lt_iff_le_not_ge.mpr ⟨Subset.trans hz inter_subset_left,fun hh => (hz (hh hx)).2 hu⟩
  refine ((finite_maximalMembers_inside hc).biUnion fun Z hz => h Z (hl Z hz.1)).subset ?_
  rintro x ⟨hx,hu⟩
  have hD : point x ∈ inside D := singleton_subset_iff.mpr ⟨hx.1 rfl,hu⟩
  obtain ⟨Z,hZ,hxZ⟩ := exists_maximal_inside hc hD
  exact mem_iUnion₂.mpr ⟨Z,hZ,hxZ,fun W hw ht => hx.2 W (Subset.trans hw (hl Z hZ.1).le) ht⟩

/-- It suffices to test the whole smooth base with full period
dimension on every subvariety, assuming point finiteness on strictly
smaller-dimensional inputs of all systems. -/
theorem of_whole_points
    (h : ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), 0 < sdim (whole B.X) →
      (∀ Z, V.data.p Z = sdim Z) →
      (∀ (A : ModelObj) (s : ℕ) (W : Variation A.M s) (Z : Subvariety A.X),
        sdim Z < sdim (whole B.X) → (optimalPoints W Z).Finite) →
      (optimalPoints V (whole B.X)).Finite) : Conjecture := by
  have hf (n : ℕ) : ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r) (Y : Subvariety B.X),
      sdim Y ≤ (n : ℤ) → (optimalPoints V Y).Finite := by
    induction n with
    | zero => exact fun _ _ _ _ hy => finite_zero hy
    | succ n ih =>
      intro B r V Y hy
      by_cases hd : 0 < sdim Y
      swap
      · exact finite_zero (le_of_not_gt hd)
      rcases (optimalPoints V Y).eq_empty_or_nonempty with he | ⟨x,hx⟩
      · rw [he]; exact finite_empty
      have hr := relative_of_optimal hx
      have hb := CodimensionTest.relative_fiber V hr.1 hr.2
      rw [B.point_dim,V.period_point,sub_self] at hb
      obtain ⟨P,hP⟩ := full_piece V Y (le_antisymm (V.period_le_sdim Y) (sub_nonpos.mp hb))
      have hh := P.dimension_of_whole
      have ht := h P.B r (V.pullback P.regular) (hh.symm ▸ hd) hP
        (fun A s W Z hz => ih A s W Z (by omega))
      rw [←inter_union_diff (optimalPoints V Y) P.U]
      exact (finite_on_piece V Y P ht).union (finite_off_piece V Y P fun Z hz =>
        ih B r V Z (by have := sdim_strictMono B.smooth.1 hz; omega))
  intro B r D z Γ hg hi he _ hp
  have hl := D.atlas.arithmeticLevel_of_connected B.smooth z hi he
  obtain ⟨F,hF⟩ := bku_sections D.atlas hg hl.domain hp
  exact hF.finite fun T _ _ => hf (sdim T).toNat B r D.atlas T (by omega)

end
end ZilberPink.Coordinates.BKU

/-!
## Choosing anchors among the optimal points

Finitely many fibers of the moving adjoint suffice. In each
test the chosen anchor is itself optimal for the system
obtained by adjoining its fiber.
-/

namespace ZilberPink.Coordinates
open Set WeightedVariation RankSections ConjugateCount
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
local notation "E" => whole B.X

/-- Each point remains optimal when the other point's fiber is adjoined.
The individual ranks agree. No equality of the joint rank with either
individual rank is being assumed. -/
def FrozenOne.reciprocal (W : WeightedVariation B.M 0) (u : B.X) : Set B.X :=
  {x ∈ optimalPoints (W.V.frozenPair u) E | u ∈ optimalPoints (W.V.frozenPair x) E ∧
    x ∈ optimalPoints (W.V.frozenPair x) E ∧ W.V.pointOrbitRank x = W.V.pointOrbitRank u}

theorem Variation.MonodromySplit.reciprocal_cover (D : V.MonodromySplit B.smooth z) :
    let W := D.moving.weighted
    ∃ S : Set B.X, S.Finite ∧ (∀ u ∈ S, u ∈ optimalPoints (W.V.frozenPair u) E) ∧
      optimalPoints V E ⊆ ⋃ u ∈ S, FrozenOne.reciprocal (B:=B) W u := by
  intro W
  let C := D.fixed.weighted
  have he : (W.plus C).V.data.e = V.data.e := by
    funext Z
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim]
    exact congrArg (· - sdim Z) (D.orbit Z)
  let A := optimalPoints V E
  have ha {x : B.X} (hx : x ∈ A) : point x ∈ optima (W.plus C).V.data.e (inside (E : Set B.X)) := by
    rw [he]
    exact hx
  let K := FrozenOne.kernel (B:=B) C W z
  have ho {x u : B.X} (hx : x ∈ A) (hk : K u = K x) : x ∈ optimalPoints (W.V.frozenPair u) E :=
    FrozenOne.optimal C W z D.zero hk.le rfl (ha hx)
  let b := fun x : B.X => (K x,W.V.pointOrbitRank x)
  let I := b '' A
  have hi : I ⊆ range K ×ˢ Icc 0 (W.V.data.a E) := by
    rintro _ ⟨x,_,rfl⟩
    have hn : 0 ≤ W.V.pointOrbitRank x := by rw [←W.V.domain_point];exact Int.natCast_nonneg _
    exact ⟨mem_range_self x,hn,(W.V.domain_isGreatest E).2 ⟨x,mem_univ _,rfl⟩⟩
  haveI : Finite I := (((FrozenOne.kernel_finite C W z).prod (finite_Icc _ _)).subset hi).to_subtype
  choose t ht he using fun i : I => i.property
  refine ⟨range t,finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ho (ht i) rfl
  intro x hx
  let i : I := ⟨b x,mem_image_of_mem _ hx⟩
  have hk : K (t i) = K x := congrArg Prod.fst (he i)
  exact mem_iUnion₂.mpr ⟨t i,mem_range_self _,ho hx hk,ho (ht i) hk.symm,ho hx rfl,
    (congrArg Prod.snd (he i)).symm⟩

namespace BKU

/-- Only whole smooth bases with full period rank on every subvariety
are tested. The frozen fiber is an optimal point of its own test. -/
theorem of_reciprocal_points
    (h : ∀ (A : ModelObj) (W : WeightedVariation A.M 0) (z : A.X), ArithmeticSamples.Moving W z →
      z ∈ optimalPoints (W.V.frozenPair z) (whole A.X) →
      (∀ Z < whole A.X, (optimalPoints (W.V.frozenPair z) Z).Finite) →
      (FrozenOne.reciprocal (B:=A) W z).Finite) : Conjecture := by
  apply of_whole_points
  intro B r V hd hp ih
  rcases (optimalPoints V (whole B.X)).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he];exact finite_empty
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth x
  have hx' : point x < whole B.X :=
    lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne)
  have ht := hx.2 _ Subset.rfl hx'
  rw [V.source_defect_point] at ht
  obtain ⟨hr,_,ha⟩ := ArithmeticSamples.ranks_of_drop D ht
  let W := D.moving.weighted
  have hm (u : B.X) : ArithmeticSamples.Moving W u :=
    ⟨D.fullLie.at_point u,D.moving_rank_at,D.noMonodromyInvariants.at_point u,hr,hd,ha,
      fun Y => (congrFun D.moving_period Y).trans (hp Y)⟩
  obtain ⟨S,hS,hu,hV⟩ := D.reciprocal_cover
  refine (hS.biUnion fun u hh => h B W u (hm u) (hu u hh) ?_).subset hV
  exact fun Z hz => ih B _ _ Z (sdim_strictMono B.smooth.1 hz)

end BKU
end
end ZilberPink.Coordinates
