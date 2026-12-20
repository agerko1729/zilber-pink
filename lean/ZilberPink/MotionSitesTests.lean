import ZilberPink.MotionSitesAdjoints
import ZilberPink.MotionReturnConclusion

/-!
# The exceptional moving trace criterion in bounded degree
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x y z : punctured P}
    {e : Change ⟨P,x⟩ ⟨P,y⟩} {f : Change ⟨P,y⟩ ⟨P,z⟩}

open Equations.Filtered
variable {r : ℕ} {V : Variation (model P) r}

theorem OmissionTest.moving (h : OmissionTest P) {w : Space P}
    (D : V.MonodromySplit (smooth P) w) (x : punctured P) : OmitsDisks D.moving.variation x := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark (defaultMark P))
  have he := (omissionTest_iff_adjoints P).mp h E.s E.moving.variation (moving_mem E)
  exact (omissions_change_split E D).mp (omitsDisks_change he x)

theorem OmissionTest.realization (h : OmissionTest P) (V : Variation (model P) r) :
    Nonempty (V.MovingLoopRealization (smooth P)) := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark (defaultMark P))
  have hx := defaultMark_algebraic P
  exact TubeModel.realization_of_motion hx D ((h.moving D _).aligns hx)

theorem omissionTest_iff (P : Finset ℂ) : OmissionTest P ↔
    ∀ (V : WeightedVariation (model P) 0) (z : Space P), V.V.FullMonodromyLie (smooth P) z →
      ∃ (x : punctured P) (E : V.V.MonodromySplit (smooth P) (ClosedFamily.mark x)),
        IsAlgebraic ℚ x.val ∧ OmitsDisks E.moving.variation x := by
  let x := defaultMark P
  constructor
  · intro h V z _
    obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth (smooth P) (ClosedFamily.mark x)
    exact ⟨x,D,defaultMark_algebraic P,h.moving D x⟩
  intro h
  apply (omissionTest_iff_adjoints P).mpr
  rintro r W ⟨hw,hL,D,hC⟩
  obtain ⟨y,E,_,ho⟩ := h ⟨r,W,hw⟩ (ClosedFamily.mark x) hL
  have he : OmitsDisks D.moving.variation x := (omissions_change_split E D).mp (omitsDisks_change ho x)
  have hr : r = D.s := W.rank_eq_of_loop_trace D.moving.variation (ClosedFamily.mark x) (hC _)
  exact (omission_of_equal_rank hr hC).mpr he

end
end ZilberPink.ScottMotion

namespace ZilberPink.Coordinates.TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension AffineLine

/-- A normalized trace test over the exceptional configurations, with
one ordinary point and finitely many choices of system per rank. -/
def BoundedDegreeTraceTest : Prop :=
  ∀ (P : Finset ℂ), AlwaysExceptional P → (∃ u ∈ P, ¬ IsAlgebraic ℚ u) →
    (RankBound P 1 → P ∈ Filtered.isolatedConfigurations) → ScottMotion.OmissionTest P

theorem exceptionalTraceTest_iff_boundedDegree : ExceptionalTraceTest ↔ BoundedDegreeTraceTest :=
  ⟨fun h P a b c => (ScottMotion.omissionTest_iff P).mpr (h P a b c),
    fun h P a b c => (ScottMotion.omissionTest_iff P).mp (h P a b c)⟩

theorem analyticZilberPink_iff_rational_of_boundedDegree (h : BoundedDegreeTraceTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_omissions (exceptionalTraceTest_iff_boundedDegree.mpr h)

end ZilberPink.Coordinates.TubeModel
