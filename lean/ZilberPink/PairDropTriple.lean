import ZilberPink.PairDropAxis
import ZilberPink.SmoothOrbit

/-!
# Pairwise genericity in a triple

A generic group over a subvariety can be taken in a
marking through the given point. If a projection already
has maximal orbit rank there, the generic Lie algebra
projects into the point Lie algebra of that factor.
-/

namespace ZilberPink.Coordinates.PairDrop

open Set HodgeSum WeightedVariation PairGain
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V Z : WeightedVariation B.M w) {Y : Subvariety B.X} {x y : B.X}

theorem map_at_max {P : MTQuotient U.r V.r} (hx : x ∈ (Y : Set B.X)) (hy : y ∈ (Y : Set B.X))
    (h : U.V.ChartQuotient V.V x x P x) (k : U.V.ChartQuotient V.V x x P y)
    (hi : U.V.pointLieSpace x ≤ U.V.chartLieSpace k.1) (hm : V.V.pointOrbitRank x = V.V.data.a Y) :
    (U.V.chartLieSpace k.1).map P.l = V.V.pointLieSpace x := by
  obtain ⟨_,_,hl,_⟩ := h.projection (U.weight.trans V.weight.symm)
  obtain ⟨_,_,hr,_⟩ := k.projection (U.weight.trans V.weight.symm)
  change (U.V.pointLieSpace x).map P.l = V.V.pointLieSpace x at hl
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← hl]
    exact Submodule.map_mono hi
  rw [hr,← V.V.chart_finrank k.2.1]
  exact ((V.V.group_isGreatest Y).2 ⟨y,hy,rfl⟩).trans_eq (V.V.group_of_max_orbit_smooth B.smooth hx hm).symm

private theorem left_at (h : y ∈ (U.plus V).V.patch x) :
    (U.plus V).V.ChartQuotient U.V x x (projLeft U.r V.r) y :=
  ⟨h,h.1,U.V.directSum_compatible_left V.V (U.weight.trans V.weight.symm) h⟩

private theorem right_at (h : y ∈ (U.plus V).V.patch x) :
    (U.plus V).V.ChartQuotient V.V x x (projRight U.r V.r) y :=
  ⟨h,h.2,U.V.directSum_compatible_right V.V (U.weight.trans V.weight.symm) h⟩

private theorem identity_at (h : y ∈ U.V.patch x) : U.V.ChartQuotient U.V x x (MTQuotient.identity U.r) y :=
  ⟨h,h,MTQuotient.identity_compatible _ _ _⟩

private theorem map_block {P : MTQuotient V.r Z.r} (hx : x ∈ (Y : Set B.X)) (hy : y ∈ (Y : Set B.X))
    (hj : y ∈ (U.plus V).V.patch x) (hi : (U.plus V).V.pointLieSpace x ≤ (U.plus V).V.chartLieSpace hj)
    (h : V.V.ChartQuotient Z.V x x P x) (k : V.V.ChartQuotient Z.V x x P y)
    (hm : (U.plus Z).V.pointOrbitRank x = (U.plus Z).V.data.a Y)
    {A : Mat U.r} {R : Mat V.r} (hA : block A R ∈ (U.plus V).V.chartLieSpace hj) :
    block A (P.l R) ∈ (U.plus Z).V.pointLieSpace x := by
  have hl := chartQuotient_plus (identity_at U (U.V.covers x)) h
  have hr := chartQuotient_plus (identity_at U hj.1) k
  have he := map_at_max (U.plus V) (U.plus Z) hx hy hl hr hi hm
  rw [← he]
  exact ⟨_,hA,by change ((MTQuotient.identity U.r).plus P).l (block A R) = _
                 rw [MTQuotient.l_plus_block,MTQuotient.l_identity]⟩

theorem triple_max (hx : x ∈ (Y : Set B.X))
    (h₁ : (U.plus V).V.pointOrbitRank x = (U.plus V).V.data.a Y)
    (h₂ : (U.plus Z).V.pointOrbitRank x = (U.plus Z).V.data.a Y)
    (h₃ : (V.plus Z).V.pointOrbitRank x = (V.plus Z).V.data.a Y) :
    (U.plus (V.plus Z)).V.pointOrbitRank x = (U.plus (V.plus Z)).V.data.a Y := by
  let D := V.plus Z
  let W := U.plus D
  obtain ⟨E,hE,hn,hreg⟩ := B.M.generic_immersedPlot Y
  obtain ⟨y,hy,hj,_,_,_,hle,hr,_⟩ := W.V.regular_control_max B.smooth hx (W.V.covers x) hE hn hreg
  let S := W.V.pointLieSpace x
  let T := W.V.chartLieSpace hj
  let F := parabolicSpace W.V.label (W.V.H x x)
  have hi : S ≤ T := lieSpace_mono (W.V.markedGroup_rational (W.V.covers x)) (W.V.markedGroup_rational hj) hle
  have hT : T ≤ S ⊔ F := by
    intro X hX
    let A := (projLeft U.r D.r).l X
    let R := (projRight U.r D.r).l X
    have hb := (W.V.polarized _ _ hj).basis
    have hL := left_at U D hj
    have hR := right_at U D hj
    have he : X = block A R := eq_block_of_respects (hL.2.2.respects_lie hb hX) (hR.2.2.respects_lie hb hX)
    have hh := map_at_max W D hx hy.1 (right_chart U D x) hR hi h₃
    have hs : R ∈ D.V.pointLieSpace x := by rw [← hh]; exact ⟨X,hX,rfl⟩
    have hk : block A R ∈ T := he ▸ hX
    rw [he]
    exact triple_block U V Z x hs
      (map_block U D V hx hy.1 hj hi (left_chart V Z x) (left_at V Z hj.2) h₁ hk)
      (map_block U D Z hx hy.1 hj hi (right_chart V Z x) (right_at V Z hj.2) h₂ hk)
  have he : S ⊔ F = T ⊔ F := le_antisymm (sup_le_sup_right hi F) (sup_le hT le_sup_right)
  change Filtered.rank F S = W.V.data.a Y
  rw [← hr]
  change Filtered.rank F S = Filtered.rank F T
  have hS := Submodule.finrank_sup_add_finrank_inf_eq S F
  have hT' := Submodule.finrank_sup_add_finrank_inf_eq T F
  rw [he] at hS
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.PairDrop
