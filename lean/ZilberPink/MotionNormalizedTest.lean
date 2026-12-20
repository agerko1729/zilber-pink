import ZilberPink.CrossTubeNormalize
import ZilberPink.MotionSitesTests

/-!
# The moving trace test after normalizing two punctures
-/

namespace ZilberPink.Coordinates.TubeModel

open Set Function
open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension AffineLine
noncomputable section

/-- The exceptional conditions are imposed on this configuration itself.
They are not assumed invariant under complex affine changes. -/
def ResidualConfiguration (P : Finset ℂ) : Prop :=
  0 ∈ P ∧ 1 ∈ P ∧ 3 ≤ P.card ∧ AlwaysExceptional P ∧ (∃ u ∈ P, ¬ IsAlgebraic ℚ u) ∧
    (RankBound P 1 → P ∈ Filtered.isolatedConfigurations)

theorem residualConfiguration_of_failure {P : Finset ℂ} (h₀ : 0 ∈ P) (h₁ : 1 ∈ P) (h : ¬ FullMatches P) :
    ResidualConfiguration P := by
  have hn : 3 ≤ P.card := by
    by_contra ht
    exact h (fullMatches_of_card_le_two (by omega))
  have he : AlwaysExceptional P := by
    by_contra ht
    exact h (fullMatches_of_not_exceptional ht)
  have ha : ∃ u ∈ P, ¬ IsAlgebraic ℚ u := by
    by_contra! ht
    exact h (fullMatches_of_algebraic ht)
  refine ⟨h₀,h₁,hn,he,ha,fun hr => ?_⟩
  by_contra hi
  apply h
  intro V z hV
  obtain ⟨R⟩ := realization_rank_one hr (fun ht => (hi ht).elim) V.V
  exact V.arithmeticFullMatches_of_loopRealization (A:=ClosedFamily.plane P) hV R

/-- If matching fails, every ordered pair of distinct punctures gives
a residual configuration after the change of coordinate. -/
theorem residual_normalized {P : Finset ℂ} (h : ¬ FullMatches P) {u v : ℂ}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) : ResidualConfiguration (normalized u v P) := by
  have hu' : 0 ∈ normalized u v P := Finset.mem_image.mpr ⟨u,hu,by simp⟩
  have hv' : 1 ∈ normalized u v P := Finset.mem_image.mpr ⟨v,hv,div_self (sub_ne_zero.mpr hne.symm)⟩
  exact residualConfiguration_of_failure hu' hv' (fun ht => h ((fullMatches_iff_normalized P hne).mpr ht))

def NormalizedTraceTest : Prop :=
  ∀ P : Finset ℂ, ResidualConfiguration P → ScottMotion.OmissionTest P

/-- It even suffices to test only those configurations that remain
residual in every normalization by an ordered pair of punctures. -/
def AllPairsTraceTest : Prop :=
  ∀ P : Finset ℂ, ResidualConfiguration P →
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ResidualConfiguration (normalized u v P)) → ScottMotion.OmissionTest P

theorem BoundedDegreeTraceTest.normalized (h : BoundedDegreeTraceTest) : NormalizedTraceTest :=
  fun P hp => h P hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2

theorem NormalizedTraceTest.allPairs (h : NormalizedTraceTest) : AllPairsTraceTest := fun P hp _ => h P hp

theorem AllPairsTraceTest.fullMatches (h : AllPairsTraceTest) (P : Finset ℂ) : FullMatches P := by
  by_contra hn
  have ht : 1 < P.card := by
    by_contra hg
    exact hn (fullMatches_of_card_le_two (by omega))
  obtain ⟨u,hu,v,hv,he⟩ := Finset.one_lt_card.mp ht
  let Q := normalized u v P
  have hq : ¬ FullMatches Q := fun ha => hn ((fullMatches_iff_normalized P he).mpr ha)
  have hd := h Q (residual_normalized hn hu hv he) (fun _ ha _ hb hc => residual_normalized hq ha hb hc)
  apply hq
  intro V z hV
  exact V.arithmeticFullMatches_of_loopRealization (A:=ClosedFamily.plane Q) hV (hd.realization V.V).some

theorem AllPairsTraceTest.oneMatch (h : AllPairsTraceTest) : OneArithmeticMatch := by
  intro p hp _ A V z hv _ _ _ _
  apply AffinePrincipal.full_match_of_plane p hp _ V z hv
  intro W b hW
  rw [h.fullMatches (AffinePrincipal.punctureSet p) W b hW]
  exact ⟨b,mem_univ _⟩

theorem analyticZilberPink_iff_rational_of_allPairs (h : AllPairsTraceTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rationalPoints_of_oneMatch h.oneMatch

theorem analyticZilberPink_iff_rational_of_normalized (h : NormalizedTraceTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_allPairs h.allPairs

end
end ZilberPink.Coordinates.TubeModel
