import ZilberPink.AlgebraicSlopeObstruction
import ZilberPink.ArithmeticLine
import ZilberPink.GraphSpread
import ZilberPink.SmoothCurves

/-!
# Why the orbit drop matters for an arithmetic base

A polarized weight-one variation of rank two on the complex affine
line admits no ordinary graph for a nonarithmetic point over its
arithmetic envelope. Yet the restricted graph estimates and both
locus conclusions hold. The point is not an optimum.
-/

namespace ZilberPink.Coordinates.AlgebraicSlope

open Set

/-- The base and input are arithmetic. There is no claim that
the constant splitting has a path-geometric realization. -/
theorem affine_line_obstruction :
    let M := AffineLine.model ∅
    let V := variation M
    ∃ x : AffineLine.Space ∅,
      ¬ Chow.DefinedOverAlgebraics M.chow {x} ∧
      AffineLine.stable.envelope (point x) = whole (AffineLine.Space ∅) ∧
      (¬ ∃ q : V.MarkedGraph (AffineLine.stable.envelope (point x)), q.OrdinaryInput (point x)) ∧
      point x ∉ optima V.data.e (inside univ) ∧
      (∃ b c, V.GraphEstimates AffineLine.stable univ b c) ∧
      ∀ (z : AffineLine.Space ∅) (A : Set (AffineLine.Space ∅)), IsClosed A →
        V.ImageLocusConclusion z A := by
  let M := AffineLine.model ∅
  let V := variation M
  obtain ⟨x, hn, he⟩ := AffineLine.exists_nonarithmetic_point AffineLine.stable
  have hg := V.graphEstimates_low_rank AffineLine.stable M.definedOverAlgebraics_univ
    (by decide) (fun _ => 2)
  have hs := AffineLine.smooth ∅
  refine ⟨x, hn, he, ?_, ?_, ⟨_, _, hg⟩, ?_⟩
  · rintro ⟨q, hq⟩
    exact not_ordinaryInput q hq
  · exact fun ho => hn ((hg.finite_defined hs).2 (point x) ho)
  · exact fun z _ ha => V.imageConclusion_curve_low_rank_smooth hs
      (AffineLine.sdim_whole ∅).le (by decide) z ha

end ZilberPink.Coordinates.AlgebraicSlope
