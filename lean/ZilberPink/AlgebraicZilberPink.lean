import ZilberPink.BBTAtypical
import ZilberPink.DegreeZilberPink

/-!
# Universal integral statements with an algebraic period image
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- Existence of a reduced algebraic period image in coordinates.
The target need not be smooth. This assertion is open in Lean. -/
def AlgebraicPeriodModels : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f

/-- Universal finiteness at levels with a supplied algebraic period image. -/
def FactoredZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ →
  ∀ (T : Type) [TopologicalSpace T] [IrreducibleSpace T] (m : ℕ)
    (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f →
      FiniteUnion (D.atlas.algebraicAtypical F.regular)

/-- Require existence as well as finiteness to avoid vacuity at levels
without a constructed model. Both parts are open here. -/
def AlgebraicZilberPink : Prop := AlgebraicPeriodModels ∧ FactoredZilberPink

theorem AnalyticZilberPink.factored (h : AnalyticZilberPink) : FactoredZilberPink := by
  intro B r D z Γ hg hl T _ _ m N F hd
  rw [← F.atypical_eq hl.domain hd]
  exact h B r D z Γ hg hl

theorem AlgebraicZilberPink.analytic (h : AlgebraicZilberPink) : AnalyticZilberPink := by
  intro B r D z Γ hg hl
  obtain ⟨T,i,j,m,N,F,hd⟩ := h.1 B r D z Γ hg hl
  letI := i
  letI := j
  rw [F.atypical_eq hl.domain hd]
  exact h.2 B r D z Γ hg hl T m N F hd

theorem algebraicZilberPink_iff_analytic :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ AnalyticZilberPink :=
  ⟨fun h => ⟨h.1,h.analytic⟩,fun h => ⟨h.1,h.2.factored⟩⟩

theorem algebraicZilberPink_iff_degree :
    AlgebraicZilberPink ↔ AlgebraicPeriodModels ∧ PointDegreeBound := by
  rw [algebraicZilberPink_iff_analytic,analyticZilberPink_iff_degree]

theorem factoredZilberPink_small_or_full (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    {T : Type} [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ} {N : ProjectiveModel T m}
    (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N) (hd : DenseRange F.f)
    (h : r ≤ 3 ∨ sdim (whole T) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1 ∨
      sdim (whole T) = D.atlas.data.a (whole B.X)) :
    FiniteUnion (D.atlas.algebraicAtypical F.regular) := by
  rw [← F.atypical_eq hl.domain hd]
  apply analyticZilberPink_small_or_full B D z Γ hg hl
  rwa [F.period_dimension hl.domain,F.regular.imageClosure_whole hd]
end
end ZilberPink.Coordinates
