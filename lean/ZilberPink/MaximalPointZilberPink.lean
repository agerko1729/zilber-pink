import ZilberPink.EmbeddedFinitePoints
import ZilberPink.EmbeddedSystemInduction
import ZilberPink.EmbeddedZilberPink

/-!
# The entire conjecture reduces to maximal atypical singletons in weight one
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- A universal test only of singletons that are themselves maximal
atypical special subvarieties. The level and weight are fixed. -/
def MaximalPointTest : Prop := ∀ E : EmbeddedSystem, E.maximalPoints.Finite

/-- One may discard all points below any one height cutoff, which can
depend on the system. Density is Zariski density on the source. -/
def MaximalPointNonDensity : Prop :=
  ∀ E : EmbeddedSystem, ∃ H, ¬ Dense (E.above H)

theorem MaximalPointTest.nondense (h : MaximalPointTest) : MaximalPointNonDensity := by
  intro E
  obtain ⟨H,hH⟩ := E.finite_iff_bounded.mp (h E)
  refine ⟨H,fun hd => ?_⟩
  obtain ⟨x,hx,h'⟩ := hd.nonempty
  exact h'.not_ge (hH x hx)

theorem MaximalPointNonDensity.smaller (h : MaximalPointNonDensity) (n : ℕ) : SmallerOrbitTests n := by
  induction n with
  | zero =>
    intro B _ _ hd _
    have ht : 0 ≤ sdim (whole B.X) := Int.natCast_nonneg _
    omega
  | succ n ih =>
    refine ih.step fun E he => ?_
    obtain ⟨H,hH⟩ := h E
    exact Classical.byContradiction fun hb => hH (E.dense_above ih he hb H)

theorem MaximalPointNonDensity.points (h : MaximalPointNonDensity) : EmbeddedPointBound := by
  intro d p hp B W z Γ F he
  let E : EmbeddedSystem := ⟨d,p,hp,W,z,F,he⟩
  have hd : sdim (whole B.X) < (↑(d+1) : ℤ) := by rw [AffinePrincipal.dimension]; omega
  exact (h.smaller (d+1) B _ W.V hd (E.period _)).points

/-- Both universal sides remain unproved. -/
theorem analyticZilberPink_iff_maximalPoints : AnalyticZilberPink ↔ MaximalPointTest :=
  ⟨fun h E => E.finite_of_analytic h,fun h => analyticZilberPink_iff_embeddedPoints.mpr h.nondense.points⟩

theorem analyticZilberPink_iff_maximalPointNonDensity : AnalyticZilberPink ↔ MaximalPointNonDensity :=
  ⟨fun h => (analyticZilberPink_iff_maximalPoints.mp h).nondense,
    fun h => analyticZilberPink_iff_embeddedPoints.mpr h.points⟩

theorem analyticZilberPink_iff_maximalPointHeight : AnalyticZilberPink ↔
    ∀ E : EmbeddedSystem, ∃ H : ℕ, ∀ x ∈ E.maximalPoints, E.V.intrinsicHeight (point x) ≤ H := by
  rw [analyticZilberPink_iff_maximalPoints,MaximalPointTest]
  exact forall_congr' fun E => E.finite_iff_bounded

/-- Failure would give one embedded system with Zariski-dense maximal
atypical points above every intrinsic height. -/
theorem not_analyticZilberPink_iff_dense_maximalPoints :
    ¬ AnalyticZilberPink ↔ ∃ E : EmbeddedSystem, ∀ H : ℕ, Dense (E.above H) := by
  rw [analyticZilberPink_iff_maximalPointNonDensity,MaximalPointNonDensity]
  push Not
  rfl
end
end ZilberPink.Coordinates
