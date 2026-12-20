import ZilberPink.BKUComparisonPoint
import ZilberPink.BKUSlopeEnd
import ZilberPink.AtypicalLocusResidual

/-!
# The comparison on all stable weight-zero systems is false
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ModelObj

theorem Variation.MeasurementEstimates.rank_zero_of_algebraic_flag
    {B : ModelObj} {r : ℕ} {V : Variation B.M r} (h : V.MeasurementEstimates)
    (hb : B.M.StableOverAlgebraics) {x : B.X} (ha : Chow.DefinedOverAlgebraics B.M.chow {x})
    (hf : V.AlgebraicFlagAt x) : V.pointOrbitRank x = 0 :=
  (((h.jetEstimates B.smooth hb).interior B.smooth hb).displaced B.smooth hb univ)
    |>.rank_zero_of_algebraic_flag hb (mem_univ x) ha hf

namespace AlgebraicSlope

/-- Failure already on the first power, even of a point base. -/
theorem not_first_measurement (B : ModelObj) (hb : B.M.StableOverAlgebraics) :
    ¬ (origin.joint B (fixedEnd B.M) 1).V.MeasurementEstimates := by
  let S := origin.power B 1
  have hs : S.M.StableOverAlgebraics := origin.power_stable B origin_stable hb 1
  let y := Classical.arbitrary S.X
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (S.M.nonzero y)
  obtain ⟨u,hu,_⟩ := hs.exists_algebraicPoint_seq S.M.definedOverAlgebraics_univ (mem_univ y) hj
  let x := u 0
  letI := S.M.t1
  have hx : Chow.DefinedOverAlgebraics S.M.chow {x} := by
    rw [← closure_singleton]
    apply hs.closure_defined_of_algebraicPoint
    rintro z rfl
    exact (hu 0).2.2
  rw [joint_one]
  let W := WeightedVariation.pullback (origin.M.regular_snd B.M) (fixedEnd B.M)
  change ¬ W.V.MeasurementEstimates
  intro h
  have hf : W.V.AlgebraicFlagAt x := by
    intro i hi
    exact ⟨W.V.H i x,(W.V.polarized i x hi).basis,end_algebraic,fun _ => rfl⟩
  have he := Variation.MeasurementEstimates.rank_zero_of_algebraic_flag (B:=S) h hs hx hf
  have hr := fixedEnd_rank B.M (ProjectiveModel.Product.snd x)
  exact hr.ne' he

theorem not_comparedPowers (B : ModelObj) (hb : B.M.StableOverAlgebraics) :
    ¬ B.ComparedPowers (fixedEnd B.M) :=
  fun h => not_first_measurement B hb (h.measured 1).1

end AlgebraicSlope

/-- The blanket premise in the older reductions admits no proof. -/
theorem not_arithmeticPowerComparisons : ¬ ArithmeticPowerComparisons :=
  fun h => AlgebraicSlope.not_comparedPowers origin origin_stable (h _ _ origin_stable)

end
end ZilberPink.Coordinates
