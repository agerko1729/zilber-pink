import ZilberPink.PairLossRank

/-!
# Comparing two independent Lie ideals in one marking

The formulas at points can also be used with a common
marking. Inclusion of the joint Lie algebra then implies
inclusion of both derived ideals in that marking.
-/

namespace ZilberPink.Coordinates.PairLoss

open Set PairGain WeightedVariation HodgeSum
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V T : WeightedVariation B.M w) {x y : B.X}

private def pin (h : y ∈ U.V.patch x) : WeightedVariation B.M w :=
  ⟨U.r,constantVariation B.M U.V.weight U.V.label (U.V.Q x) (U.V.H x y) (U.V.polarized _ _ h),U.weight⟩

def markedRestriction (h : y ∈ (U.plus V).V.patch x) : Submodule ℂ (Mat U.r) :=
  derivedSpan (U.V.markedGroup x y) ⊓
    ((U.plus V).V.chartLieSpace h ⊓ (projRight U.r V.r).l.ker).map (projLeft U.r V.r).l

theorem chart_identity (h : y ∈ (U.plus (V.plus T)).V.patch x) :
    (U.plus (V.plus T)).V.pointOrbitRank y - (V.plus T).V.pointOrbitRank y +
        Filtered.rank (parabolicSpace U.V.label (U.V.H x y))
          (markedRestriction U V ⟨h.1,h.2.1⟩ ⊔ markedRestriction U T ⟨h.1,h.2.2⟩) =
      ((U.plus V).V.pointOrbitRank y - V.V.pointOrbitRank y) +
        ((U.plus T).V.pointOrbitRank y - T.V.pointOrbitRank y) := by
  rw [(U.plus (V.plus T)).V.chart_orbitRank h, (V.plus T).V.chart_orbitRank h.2,
    (U.plus V).V.chart_orbitRank ⟨h.1,h.2.1⟩,V.V.chart_orbitRank h.2.1,
    (U.plus T).V.chart_orbitRank ⟨h.1,h.2.2⟩,T.V.chart_orbitRank h.2.2]
  exact point_identity (pin U h.1) (pin V h.2.1) (pin T h.2.2) y

private theorem projection_le {P : MTQuotient U.r V.r}
    (h : U.V.ChartQuotient V.V x x P x) (k : U.V.ChartQuotient V.V x x P y)
    (hi : U.V.pointLieSpace x ≤ U.V.chartLieSpace k.1) : V.V.pointLieSpace x ≤ V.V.chartLieSpace k.2.1 := by
  obtain ⟨_,_,hl,_⟩ := h.projection (U.weight.trans V.weight.symm)
  obtain ⟨_,_,hr,_⟩ := k.projection (U.weight.trans V.weight.symm)
  change (U.V.pointLieSpace x).map P.l = V.V.pointLieSpace x at hl
  rw [← hl,← hr]
  exact Submodule.map_mono hi

private theorem left_at (h : y ∈ (U.plus V).V.patch x) :
    (U.plus V).V.ChartQuotient U.V x x (projLeft U.r V.r) y :=
  ⟨h,h.1,U.V.directSum_compatible_left V.V (U.weight.trans V.weight.symm) h⟩

private theorem right_at (h : y ∈ (U.plus V).V.patch x) :
    (U.plus V).V.ChartQuotient V.V x x (projRight U.r V.r) y :=
  ⟨h,h.2,U.V.directSum_compatible_right V.V (U.weight.trans V.weight.symm) h⟩

theorem markedRestriction_le (h : y ∈ (U.plus V).V.patch x)
    (hi : (U.plus V).V.pointLieSpace x ≤ (U.plus V).V.chartLieSpace h) :
    restriction U V x ≤ markedRestriction U V h := by
  refine inf_le_inf ?_ (Submodule.map_mono (inf_le_inf_right _ hi))
  have hl := projection_le (U.plus V) U (left_chart U V x) (left_at U V h) hi
  apply Submodule.span_le.mpr
  rintro _ ⟨A,hA,D,hD,rfl⟩
  exact bracket_mem_derivedSpan (hl hA) (hl hD)

theorem joint_restriction_le (h : y ∈ (U.plus (V.plus T)).V.patch x)
    (hi : (U.plus (V.plus T)).V.pointLieSpace x ≤ (U.plus (V.plus T)).V.chartLieSpace h) :
    restriction U V x ⊔ restriction U T x ≤ markedRestriction U V ⟨h.1,h.2.1⟩ ⊔ markedRestriction U T ⟨h.1,h.2.2⟩ := by
  have hh (z : B.X) (hz : z ∈ U.V.patch x) : U.V.ChartQuotient U.V x x (MTQuotient.identity U.r) z :=
    ⟨hz,hz,MTQuotient.identity_compatible _ _ _⟩
  have h₀ := hh x (U.V.covers x)
  have h₁ := hh y h.1
  refine sup_le_sup (markedRestriction_le U V _ ?_) (markedRestriction_le U T _ ?_)
  · exact projection_le (U.plus (V.plus T)) (U.plus V)
      (chartQuotient_plus h₀ (left_chart V T x)) (chartQuotient_plus h₁ (left_at V T h.2)) hi
  exact projection_le (U.plus (V.plus T)) (U.plus T)
    (chartQuotient_plus h₀ (right_chart V T x)) (chartQuotient_plus h₁ (right_at V T h.2)) hi

end
end ZilberPink.Coordinates.PairLoss
