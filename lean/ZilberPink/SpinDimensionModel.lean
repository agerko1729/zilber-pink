import ZilberPink.SpinDimensionGeneric
import ZilberPink.ComparisonInverseLie

/-! On a moving adjoint the number of ternary factors is the generic domain dimension. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {ι : Type} [Fintype ι] {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    (D : V.MonodromySplit A.smooth z)

theorem moving_domain_eq
    (h : ∀ x, ∃ (F : ι → Frame) (P : ι → MTQuotient D.s 3),
      Splits F P D.moving.variation.label (D.moving.variation.H x x)) :
    D.moving.variation.data.a (whole A.X) = Fintype.card ι := by
  let W := D.moving.variation
  have hw : W.weight = 0 := D.moving.weighted.weight
  obtain ⟨x,hx,he⟩ := (W.group_isGreatest (whole A.X)).1
  obtain ⟨F,P,hP⟩ := h x
  have hg : W.dimPointLie x = D.s :=
    he.trans ((D.fullLie.group_dimension z).trans (D.moving_rank_at z))
  have hB : Polarized 0 W.label (W.Q x) (W.H x x) := hw ▸ W.polarized x x (W.covers x)
  have hh : D.s ≤ finrank ℂ (Joint.L hB) := by
    simpa only [Variation.dimPointLie,Variation.pointLieSpace,Joint.L,hw] using hg.ge
  have ht : W.pointOrbitRank x = Fintype.card ι := by
    simpa only [Variation.pointOrbitRank,Variation.pointLieSpace,Joint.rank,Joint.L,hw] using hP.full_of_finrank hB hh
  exact (W.orbit_of_max_group_smooth A.smooth hx he).symm.trans ht

theorem moving_drop_iff
    (h : ∀ x, ∃ (F : ι → Frame) (P : ι → MTQuotient D.s 3),
      Splits F P D.moving.variation.label (D.moving.variation.H x x))
    {x i : A.X} (hi : x ∈ D.moving.variation.patch i) {F : ι → Frame} {P : ι → MTQuotient D.s 3}
    (hs : Splits F P D.moving.variation.label (D.moving.variation.H i x)) :
    D.moving.variation.pointOrbitRank x < D.moving.variation.data.a (whole A.X) ↔
      (∃ i, (F i).rank = 0) ∨
        ∃ i j, i ≠ j ∧ (F i).rank = 1 ∧ (F j).rank = 1 ∧ (F i).Matches (F j) := by
  rw [moving_domain_eq D h,D.moving.variation.chart_orbitRank hi]
  have hw : D.moving.variation.weight = 0 := D.moving.weighted.weight
  have hb := D.moving.variation.polarized i x hi
  rw [hw] at hb
  simpa only [Joint.rank,Joint.L,Variation.chartLieSpace,hw] using hs.drop_iff hb

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
