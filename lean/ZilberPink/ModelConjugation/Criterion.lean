import ZilberPink.GlobalCounts.Criterion
import ZilberPink.ModelConjugation.Factors

/-!
# The remaining arithmetic tests

For the degree bound it suffices to work on an input whose
moving orbit has dimension larger than the source. For transport
of a defect drop there must also be a rationally simple ideal
of filtered rank at least two, and the systems covered by the
filling-source theorem may be omitted.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set ConjugateCount HorizontalDimension RankSections RationalAdvance
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)

/-- This tests the dimension of the orbit of the filtration. -/
def LargeIdeal : Prop :=
  ∃ J : Submodule ℂ (Mat r), RationalSpace J ∧ J ≤ lieSpace (V.rational_algebraicMonodromy z) ∧
    (∀ A ∈ lieSpace (V.rational_algebraicMonodromy z), ∀ T ∈ J, A*T - T*A ∈ J) ∧
    J ≠ ⊥ ∧ NoProperRationalIdeal J ∧ 2 ≤ Filtered.rank (parabolicSpace V.label (V.H z z)) J

theorem invariant_of_no_large_ideal (h : ¬ LargeIdeal (B := B) V z) : DomainInvariant (B := B) V := by
  apply SmallIdeals.invariant (z:=z)
  refine SmallIdeals.of_simple V z fun J hr hsub hb hn hi => ?_
  by_contra he
  exact h ⟨J,hr,hsub,hb,hn,hi,by omega⟩

/-- An optimal point on a positive-dimensional input forces a
strict drop even in the moving part alone. -/
private theorem moving_large {Y : Subvariety B.X} (hd : 0 < sdim Y) {x : B.X}
    (hx : x ∈ optimalPoints V Y) : sdim Y < V.restrictedMonodromyRank Y := by
  have hn : point x ≠ Y := ne_of_apply_ne sdim ((B.point_dim _).trans_lt hd).ne
  have he := hx.2 Y Subset.rfl (lt_of_le_of_ne hx.1 hn)
  have hm := V.stationary_rank_antitone (show point x ≤ Y from hx.1)
  change V.data.a Y - V.restrictedMonodromyRank Y ≤
    V.data.a (point x) - V.restrictedMonodromyRank (point x) at hm
  change V.data.a (point x) - sdim (point x) < V.data.a Y - sdim Y at he
  rw [B.point_dim] at he
  rw [V.restricted_rank_zero (V.period_point _)] at hm
  omega

theorem finiteOptima_iff_remaining :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, 0 < sdim Y → V.data.p Y = sdim Y →
      sdim Y < V.restrictedMonodromyRank Y →
      DegreeEstimate V Y ∧ (LargeIdeal (B := B) V z → ¬ RegularFactors (B := B) V → ConjugateDrop V Y) := by
  rw [finiteOptima_iff_conjugate_degree]
  constructor
  · intro h Y hd hp _
    exact ⟨(h Y hd hp).2,fun _ _ => (h Y hd hp).1⟩
  intro h Y hd hp
  by_cases hm : sdim Y < V.restrictedMonodromyRank Y
  · obtain ⟨hD,hG⟩ := h Y hd hp hm
    refine ⟨?_,hD⟩
    by_cases hj : LargeIdeal (B := B) V z
    · by_cases hf : RegularFactors (B := B) V
      · exact hf.invariant.drop hd
      exact hG hj hf
    exact (invariant_of_no_large_ideal V z hj).drop hd
  exact ⟨⟨∅,fun _ _ _ _ _ hx => (hm (moving_large V hd hx)).elim⟩,
    fun _ => ⟨0,0,fun _ hx => (hm (moving_large V hd hx)).elim⟩⟩

end
end ZilberPink.Coordinates.ModelConjugation

namespace ZilberPink.Coordinates.BKU
open ConjugateCount ModelConjugation
noncomputable section

theorem conjecture_iff_remaining_arithmetic :
    Conjecture ↔
      ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0),
        let B := AffinePrincipal.obj p hp
        ∀ (W : WeightedVariation B.M 0) (z : B.X), W.V.FullMonodromyLie B.smooth z →
          4 ≤ W.r → (∀ x, W.V.monodromyDimension x = W.r) →
          0 < d → W.V.data.p (whole B.X) = d → (d : ℤ) < W.V.data.a (whole B.X) →
          ∀ Y : Subvariety B.X, 0 < sdim Y → W.V.data.p Y = sdim Y →
            sdim Y < W.V.restrictedMonodromyRank Y →
            DegreeEstimate W.V Y ∧
              (LargeIdeal (B := B) W.V z → ¬ RegularFactors (B := B) W.V → ConjugateDrop W.V Y) := by
  rw [conjecture_iff_conjugate_degree]
  constructor
  · intro h d p hp B W z hF hr hm hd he ha
    exact (finiteOptima_iff_remaining W.V z).mp
      ((finiteOptima_iff_conjugate_degree W.V).mpr (h d p hp W z hF hr hm hd he ha))
  intro h d p hp B W z hF hr hm hd he ha
  exact (finiteOptima_iff_conjugate_degree W.V).mp
    ((finiteOptima_iff_remaining W.V z).mpr (h d p hp W z hF hr hm hd he ha))

end
end ZilberPink.Coordinates.BKU
