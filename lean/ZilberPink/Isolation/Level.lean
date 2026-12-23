import ZilberPink.Isolation.Excess
import ZilberPink.Isolation.Rank

/-!
# Monodromy level on an input of unchanged generic rank
-/

/-!
## Relative orbit loss on a smooth piece

A rank-preserving restriction keeps the generic group in each
marking. This allows a horizontal bound on a smooth piece to
test the ambient monodromy ideals, even if some monodromy is
lost on restriction.
-/

namespace ZilberPink.Coordinates.Variation

open Set
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem genericGroup_pullback_of_orbit_eq {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ha : (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X)) (x : A.X) :
    (V.pullback hf).genericGroup x = V.genericGroup (f x) := by
  letI := A.M.pathConnected_points
  let W := V.pullback hf
  obtain ⟨y, _, hy⟩ := (W.domain_isGreatest (whole A.X)).1
  have hu := W.group_of_max_orbit_smooth A.smooth (Y := whole A.X) (mem_univ y) hy
  have hv := V.group_of_max_orbit_smooth B.smooth (Y := whole B.X) (mem_univ (f y)) (hy.trans ha)
  let γ := PathConnectedSpace.somePath (A.M.point y) (A.M.point x)
  rw [W.genericGroup_eq_transport A.smooth hu γ, V.genericGroup_eq_transport B.smooth hv (hf.onPath γ),
    V.pullback_transportChange hf γ]
  rfl

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.OrbitLoss

open Set PairLoss
noncomputable section
variable {B : ModelObj} {w : ℤ} {z : B.X}

/-- An unchanged full, rationally simple factor above level one
contributes no additional loss if no subvariety of the input
through the chosen point has excessive loss for the pair. -/
theorem pair_loss_on_piece (U V : WeightedVariation B.M w) {Y : Subvariety B.X}
    (P : SmoothPiece B Y) (x : P.B.X) (hh : Higher (B := B) z U 1)
    (ha : (U.plus V).V.data.a Y = (U.plus V).V.data.a (whole B.X))
    (hu : U.V.pointOrbitRank (P.val x) = U.V.data.a (whole B.X))
    (hn : ∀ W ≤ Y, P.val x ∈ (W : Set B.X) → (U.plus V).V.data.e Y ≤ (U.plus V).V.data.e W) :
    loss (U.plus V) (point (P.val x)) (whole B.X) = loss V (point (P.val x)) (whole B.X) := by
  let T := (U.plus V).V
  let J := T.pullback P.regular
  have hr : J.data.a (whole P.B.X) = T.data.a (whole B.X) := by
    rw [(T.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, ha]
  obtain ⟨W, hs, hx, hg⟩ := J.exists_special_above P.B.smooth.1 (point x)
  let Z := P.regular.imageClosure W
  have hZY : Z ≤ Y := closure_minimal
    (fun _ h => (P.range_val.subset (image_subset_range _ _ h)).2) Y.isClosed
  have hxZ : P.val x ∈ (Z : Set B.X) := subset_closure (mem_image_of_mem _ (hx rfl))
  have he : J.data.e (whole P.B.X) ≤ J.data.e W := by
    rw [P.defect_on_piece, P.image_of_whole, P.defect_on_piece]
    exact hn Z hZY hxZ
  simp only [Variation.source_defect_sdim] at he
  obtain ⟨y, hy, hy', ht⟩ := horizontal_of_special (B := P.B) J hs (by omega)
  have hl : lieSpace (J.rational_genericGroup P.B.smooth y) =
      lieSpace (T.rational_genericGroup B.smooth (P.val y)) :=
    SetLike.coe_injective (congrArg lie (T.genericGroup_pullback_of_orbit_eq P.regular hr y))
  rw [hl] at ht
  have hyZ : P.val y ∈ (Z : Set B.X) := subset_closure (mem_image_of_mem _ hy)
  have hW : J.data.a W = T.data.a Z := (T.pullback_ranks P.regular B.smooth W).2
  have hxr : T.pointOrbitRank (P.val x) = T.data.a Z :=
    ((J.domain_point x).symm.trans (J.domain_eq_smooth P.B.smooth hx hg.symm)).trans hW
  have hyr : T.pointOrbitRank (P.val y) = T.data.a Z := hy'.trans hW
  have huy := ((MovingField.left U V).max_of_max B.smooth hyZ hyr).trans
    (((MovingField.left U V).max_of_max B.smooth hxZ hxr).symm.trans hu)
  have hvy := ((MovingField.right U V).max_of_max B.smooth hyZ hyr).trans
    ((MovingField.right U V).max_of_max B.smooth hxZ hxr).symm
  have hi := (MovingField.right U V).increment B.smooth (le_whole (point (P.val x)))
  simp only [loss, Variation.domain_point] at hi ⊢
  by_contra hn'
  have hd : T.pointOrbitRank (P.val y) - V.V.pointOrbitRank (P.val y) <
      T.data.a (whole B.X) - V.V.data.a (whole B.X) := by
    rw [hyr, ← hxr, hvy]
    unfold T
    omega
  exact hh.higher (level_of_relative_pair_drop (B := B) U V hh.full hh.simple huy hd ht)

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Preserving a lower bound on monodromy level

At a common maximal point the generic group is unchanged
and the new monodromy lies in the original one.
-/

namespace ZilberPink.Coordinates.OrbitLoss
open Set
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X} {k : ℤ}

theorem MonodromyLevelAbove.pullback_of_orbit_eq (h : MonodromyLevelAbove (B := B) V z k)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ha : (V.pullback hf).data.a (whole A.X) = V.data.a (whole B.X)) (x : A.X) :
    MonodromyLevelAbove (B := A) (V.pullback hf) x k := by
  have he : lieSpace ((V.pullback hf).rational_genericGroup A.smooth x) =
      lieSpace (V.rational_genericGroup B.smooth (f x)) :=
    SetLike.coe_injective (congrArg lie (V.genericGroup_pullback_of_orbit_eq hf ha x))
  have hm : lieSpace ((V.pullback hf).rational_algebraicMonodromy x) ≤
      lieSpace (V.rational_algebraicMonodromy (f x)) := fun _ ht =>
    (EndHodge.pack_mem_lieSubspace _).mp
      (V.pullback_monodromySpace_le hf x ((EndHodge.pack_mem_lieSubspace _).mpr ht))
  intro J hj hs ht hq
  rw [he] at ht
  exact h.at_point (f x) J hj (hs.trans hm) ht hq

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Maximal special points at higher monodromy level

When each rationally simple moving ideal has level at least three,
every maximal proper special point is an isolated excessive drop.
On inputs of the original orbit rank this implication holds on a
dense open. Universal closedness of the proper special locus reduces
to finiteness of maximal proper special points on smooth bases of
full period dimension.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X} {z : B.X}
local notation "S" => whole B.X

private theorem isolated_excess_of_drop {x : B.X} (hx : x ∈ isolatedDrops (B := B) V Y)
    (he : V.pointOrbitRank x < V.data.e Y) : x ∈ V.maximalDropsIn Y := by
  refine ⟨hx.1, (V.source_defect_point x).trans_lt he, fun W hw hxW hW => hx.2.2 W hw hxW ?_⟩
  have hd := (sdim_strictMono B.smooth.1).monotone hw
  simp only [Variation.source_defect_sdim] at hW
  omega

/-- Isolation for strict and excessive losses agrees on the whole base. -/
theorem isolated_eq_of_level (hn : MonodromyLevelAboveTwo (B := B) V z) :
    isolatedDrops V S = V.maximalDropsIn S := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨hs, ht⟩, _⟩ := (isolated_whole_iff V x).mp hx
    have he := strict_of_level V hn hs ht
    rw [V.source_defect_point] at he
    exact isolated_excess_of_drop V hx he
  rintro ⟨hx, he, hm⟩
  refine ⟨hx, ?_, fun W _ hxW hW => ?_⟩
  · rw [V.source_defect_point, Variation.source_defect_sdim] at he
    have hd : 0 ≤ sdim S := Int.natCast_nonneg _
    omega
  obtain ⟨Z, _, hle, _, hZ⟩ := drop_of_level V hn hW
  exact le_antisymm (hle.trans_eq (hm Z (le_whole Z) (hle hxW) hZ)) (singleton_subset_iff.mpr hxW)

/-- On a full-orbit input, restricting a dense set of isolated
rank drops to isolated excessive drops preserves its density. -/
theorem dense_excess_of_level (hn : MonodromyLevelAboveTwo (B := B) V z)
    (ha : V.data.a Y = V.data.a S) {T : Set B.X}
    (hs : T ⊆ isolatedDrops (B := B) V Y) (hd : (Y : Set B.X) ⊆ closure T) :
    (Y : Set B.X) ⊆ closure (T ∩ V.maximalDropsIn Y) := by
  obtain ⟨P, _, _⟩ := CodimensionTest.affine_piece B Y
  let W := V.pullback P.regular
  have hr : W.data.a (whole P.B.X) = V.data.a Y := by
    rw [(V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole]
  have he : W.data.e (whole P.B.X) = V.data.e Y := by
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, hr, P.dimension_of_whole]
  have hu := hn.pullback_of_orbit_eq P.regular (hr.trans ha) (Classical.arbitrary P.B.X)
  have hi : P.val ⁻¹' isolatedDrops V Y = W.maximalDropsIn (whole P.B.X) := by
    rw [← isolated_eq_of_level W hu, isolatedDrops, isolatedDrops, hr, preimage_isolatedBelow]
  have ht := dense_preimage_piece P (fun x hx => (hs hx).1) hd
  have hm : P.val '' (P.val ⁻¹' T) ⊆ T ∩ V.maximalDropsIn Y := by
    rintro _ ⟨x, hx, rfl⟩
    have hp : x ∈ W.maximalDropsIn (whole P.B.X) := hi ▸ (show x ∈ P.val ⁻¹' isolatedDrops V Y from hs hx)
    exact ⟨hx, isolated_excess_of_drop V (hs hx) ((W.source_defect_point x).symm.trans_lt (hp.2.1.trans_eq he))⟩
  rw [← P.closure_range]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, rfl⟩
  exact closure_mono hm (image_closure_subset_closure_image P.regular.continuous ⟨x, ht x, rfl⟩)

end
end ZilberPink.Coordinates.OrbitLoss

namespace ZilberPink.Coordinates.BKU

open Set OrbitLoss
noncomputable section

/-- Finiteness is tested only at singleton components on smooth
bases of full period dimension. The criterion is universal in the
base and variation. -/
theorem high_iff_maximal_points : HighAlgebraicity ↔
    (∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r) (z : B.X),
      MonodromyLevelAboveTwo (B := B) V z → V.data.p (whole B.X) = sdim (whole B.X) →
      {x : B.X | point x ∈ maximalMembers (properSpecial (B := B) V)}.Finite) := by
  constructor
  · intro h B r V z hn hp
    have hc := h B r V z hn
    rw [← strictDrops_eq_locus] at hc
    exact ((closed_iff_isolated_finite V).mp hc (whole B.X) rfl hp).subset
      (fun x hx => (isolated_whole_iff V x).mpr hx)
  intro h B r V z hn
  rw [← strictDrops_eq_locus, closed_iff_isolated_nondense]
  intro Y ha hp hd
  obtain ⟨P, _, _⟩ := CodimensionTest.affine_piece B Y
  let W := V.pullback P.regular
  let u := Classical.arbitrary P.B.X
  have hr : W.data.a (whole P.B.X) = V.data.a (whole B.X) := by
    rw [(V.pullback_ranks P.regular B.smooth _).2, P.image_of_whole, ha]
  have ht : W.data.p (whole P.B.X) = sdim (whole P.B.X) := by
    rw [V.pullback_period P.regular B.smooth, P.image_of_whole, hp, P.dimension_of_whole]
  have hf : (isolatedDrops W (whole P.B.X)).Finite :=
    (h P.B r W u (hn.pullback_of_orbit_eq P.regular hr u) ht).subset
      (fun x hx => (isolated_whole_iff W x).mp hx)
  obtain ⟨x, _, hx⟩ := (W.domain_isGreatest (whole P.B.X)).1
  have hh : x ∈ closure (isolatedDrops W (whole P.B.X)) := isolated_dense_piece V P hd x
  rw [hf.isClosed.closure_eq] at hh
  exact hx.not_lt hh.2.1

end
end ZilberPink.Coordinates.BKU
