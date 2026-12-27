import ZilberPink.LegendrePair
import ZilberPink.BKUReturnProductRank
import ZilberPink.ABAProduct
import ZilberPink.Geometric.Centralizer
import ZilberPink.MovingPeriods.ArithmeticAnchors
import ZilberPink.MovingPeriods.Regularity

/-!
# The two numerical tests on a diagonal

The period defect falls from two to one. Full restricted monodromy
gives filtered centralizer rank zero. The orbit increment over a
single projection falls from two to zero.
-/

namespace ZilberPink.Coordinates.Variation
noncomputable section
variable {B : ModelObj} {r : ℕ} (W : Variation B.M r)

/-- Each projection of the restricted monodromy is surjective, so an
ambient monodromy tangent centralizing it vanishes in both blocks. -/
theorem disjoint_diagonal_centralizer (z : B.X) :
    let J := W.productSum W rfl
    Disjoint (lieSpace (J.rational_algebraicMonodromy ⟨z, z⟩))
      ((J.pullback B.M.regular_diagonal).monodromyCentralizer z) := by
  intro J
  have h : JointCentralizer.Blocks (r := r) (s := r) (lieSpace (J.rational_algebraicMonodromy ⟨z, z⟩)) :=
    fun _ hx => (W.productSum_lie W rfl ⟨z, z⟩ hx).2.2
  obtain ⟨hl, hr⟩ := JointCentralizer.centralizer_maps (B := B) W W rfl z h
    (J.lie_monodromy_pullback_le (A := B) (B := B.product B) B.M.regular_diagonal z)
  refine Submodule.disjoint_def.mpr fun X hx hc => ?_
  obtain ⟨h₁, h₂, he⟩ := W.productSum_lie W rfl ⟨z, z⟩ hx
  have ht := Submodule.disjoint_def.mp (W.disjoint_monodromyCentralizer z B.smooth (B.M.fixedPart B.smooth))
  have hz := ht _ h₁ (hl ⟨X, ⟨hx, hc⟩, rfl⟩).2
  have hz' := ht _ h₂ (hr ⟨X, ⟨hx, hc⟩, rfl⟩).2
  rw [he, hz, hz', Transvection.block_zero]

/-- Ranks of the external square and the closure of the diagonal. -/
def NumericalDiagonal : Prop :=
  let C := B.product B
  let U := W.pullback (B.M.regular_snd B.M)
  let V := W.pullback (B.M.regular_fst B.M)
  let J := W.productSum W rfl
  let Y : Subvariety C.X := B.M.regular_diagonal.imageClosure (whole B.X)
  (Y : Set C.X) = {u : C.X | u.fst = u.snd} ∧ Y ∈ maximalMembers J.data.numerical ∧
    J.data.p (whole C.X) = 2 ∧ J.data.p Y = 1 ∧
    J.restrictedMonodromyRank (A := C) (whole C.X) = 4 ∧ J.restrictedMonodromyRank (A := C) Y = 2 ∧
    J.CentralizerRankLE (B := C) Y 0 ∧ U.RestrictedFull (B := C) Y ∧
    J.data.a (whole C.X) = 4 ∧ J.data.a Y = 2 ∧ V.data.a (whole C.X) = 2 ∧ V.data.a Y = 2

theorem numerical_diagonal {z : B.X} (hd : sdim (whole B.X) = 1)
    (hp : W.data.p (whole B.X) = 1) (ha : W.data.a (whole B.X) = 2)
    (hf : W.FullMonodromyLie B.smooth z) : W.NumericalDiagonal (B := B) := by
  let C := B.product B
  let d := B.M.regular_diagonal
  let U : Variation C.M r := W.pullback (B.M.regular_snd B.M)
  let V : Variation C.M r := W.pullback (B.M.regular_fst B.M)
  let J : Variation C.M (r + r) := W.productSum W rfl
  let Y : Subvariety C.X := d.imageClosure (whole B.X)
  let t : C.X := ⟨z, z⟩
  have hY : (Y : Set C.X) = {u | u.fst = u.snd} := by
    apply Set.Subset.antisymm
    · exact closure_minimal (by rintro _ ⟨x, _, rfl⟩; rfl) B.M.isClosed_segre_diagonal
    · rintro ⟨x, y⟩ h
      change x = y at h
      subst y
      exact subset_closure ⟨x, Set.mem_univ _, rfl⟩
  have hpB : J.data.p (whole C.X) = 2 := by
    rw [show J.data.p (whole C.X) = _ from W.productSum_period W rfl, hp]
    rfl
  have haB : J.data.a (whole C.X) = 4 := by
    have h := W.productSum_domain_left (A := B) (B := B) W rfl hf.orbitFromMonodromy (whole B.X)
    rw [B.M.productVariety_whole B.M, ha] at h
    exact h
  have hvB : V.data.a (whole C.X) = 2 := by
    have h := (W.pullback_ranks (B.M.regular_fst B.M) B.smooth (whole (B.M.Product B.M))).2
    rw [← B.M.productVariety_whole B.M, product_image_fst (A := B) (B := B), ha,
      B.M.productVariety_whole B.M] at h
    exact h
  have hb : J.FullMonodromyLie C.smooth t := W.productSum_fullMonodromyLie W rfl hf hf t
  have hj : (J.pullback d).FullMonodromyLie B.smooth z := FullMonodromyLie.sum_of_full (B := B) hf hf rfl
  have hu : U.RestrictedFull (B := C) Y := (U.restrictedFull_iff (A := B) d rfl z).mpr hf
  have hc : J.CentralizerRankLE (B := C) Y 0 := by
    have h := ((J.restrictedFull_iff (A := B) d rfl z).mpr hj).preservesFlag
    exact fun x => (Filtered.rank_eq_zero_of_le (h x)).le
  have h₁ : W.LocalHodgeRepresentation (J.pullback d) :=
    WeightedVariation.representation_pair (U := W.asWeighted) (W := W.asWeighted) (.refl _) (.refl _)
  have h₂ : (J.pullback d).LocalHodgeRepresentation W := (W.directSum_quotient_left W rfl).representation
  have haY : J.data.a Y = 2 := (J.pullback_ranks d C.smooth _).2.symm.trans
    ((le_antisymm (h₁.orbit_le _) (h₂.orbit_le _)).trans ha)
  have hpY : J.data.p Y = 1 := (J.pullback_period d C.smooth _).symm.trans
    ((le_antisymm (h₁.period_le B.smooth _) (h₂.period_le B.smooth _)).trans hp)
  have hvY : V.data.a Y = 2 := (V.pullback_ranks d C.smooth _).2.symm.trans ha
  have hmB := (J.moving_rank_whole t).trans ((hb.orbitFromMonodromy.at_point t).trans haB)
  have hmY := (J.restrictedMonodromyRank_eq (B := B) d rfl z).trans
    ((hj.orbitFromMonodromy.at_point z).trans ((J.pullback_ranks d C.smooth _).2.trans haY))
  have hy : sdim Y = 1 := (d.sdim_imageClosure_eq_of_injOn (whole B.X)
    (fun _ _ _ _ h => congrArg (fun t : C.X => t.fst) h)).trans hd
  have hdim : sdim (whole C.X) = 2 := by
    change sdim (whole (B.M.Product B.M)) = 2
    rw [← B.M.productVariety_whole B.M, B.M.sdim_productVariety B.M, hd]
    rfl
  have larger (Z : Subvariety C.X) (h : Y < Z) : Z = whole C.X := by
    by_contra hn
    have h₃ := sdim_strictMono C.smooth.1 h
    have h₄ := sdim_strictMono C.smooth.1 (lt_of_le_of_ne (le_whole Z) hn)
    omega
  have hs : Y ∈ J.data.special := by
    obtain ⟨Z, hZ, hle, hg⟩ := J.exists_special_above C.smooth.1 Y
    rcases hle.eq_or_lt with rfl | hlt
    · exact hZ
    · have h := J.domain_eq_smooth C.smooth hle hg.symm
      rw [larger Z hlt, haY, haB] at h
      omega
  have hn : Y ∈ maximalMembers J.data.numerical := by
    refine ⟨⟨hs, ?_⟩, fun Z hZ hlt => ?_⟩
    · change J.data.a Y - J.data.p Y < J.data.a (whole C.X) - J.data.p (whole C.X)
      omega
    · rw [larger Z hlt] at hZ
      exact lt_irrefl _ hZ.2
  exact ⟨hY, hn, hpB, hpY, hmB, hmY, hc, hu, haB, haY, hvB, hvY⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre
open Coordinates AffineLine

/-- The moving factor of the Legendre pair realizes both tests. -/
theorem moving_diagonal {z : Space triple} (D : pair.MonodromySplit (smooth triple) z) :
    D.moving.variation.NumericalDiagonal (B := ⟨Space triple, 2, model triple, smooth triple⟩) := by
  obtain ⟨_, hp, ha, hf⟩ := moving_ranks D
  exact D.moving.variation.numerical_diagonal (B := ⟨Space triple, 2, model triple, smooth triple⟩)
    (sdim_whole triple) hp ha hf

theorem exists_numerical_diagonal :
    ∃ W : WeightedVariation (model triple) 0, W.r = 6 ∧
      W.V.NumericalDiagonal (B := ⟨Space triple, 2, model triple, smooth triple⟩) := by
  obtain ⟨D⟩ := pair.exists_monodromySplit_smooth (smooth triple) (Classical.arbitrary (Space triple))
  exact ⟨⟨D.s, D.moving.variation, rfl⟩, (moving_ranks D).1, moving_diagonal D⟩

end ZilberPink.Legendre
