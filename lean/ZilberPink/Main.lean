import ZilberPink.Realization
import ZilberPink.LocalBounds

/-!
# Conditional reduction with local geometric inputs

These premises state the outstanding problems in terms of covers,
transported point groups, local analytic geometry and the arithmetic
ambient realization. There is no proof of them for arbitrary
variations. See `Obligations` for the shorter numerical criterion.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Local conditions for the original variation and a separate
arithmetic condition for the ambient family of each closed input. -/
structure Inputs : Prop where
  covers : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)
  algebraicity : V.ClosedTransported
  branches : V.HasLocalBounds
  realization : ∀ A : Set X, IsClosed A → Nonempty (AmbientReduction V.data.e (inside A))

theorem obligations_of_inputs (h : Inputs V) : Obligations V :=
  ⟨V.geometry_of_localBounds h.covers h.algebraicity h.branches, h.realization⟩

theorem conclusion_of_inputs (hs : M.Smooth) (h : Inputs V) (A : Set X) (hA : IsClosed A) :
    LocusConclusion V.data A :=
  conclusion_of_obligations V hs (obligations_of_inputs V h) A hA

/-- This is an implication. Lean does not establish its quantified
premise, nor the comparison with the period-image singularity test. -/
theorem strongFiniteness_of_inputs
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth →
      ∀ (r : ℕ) (V : Variation M r), Inputs V) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A hc
  exact conclusion_of_inputs V hs (h X n M hs r V) A hc

end ZilberPink.Coordinates
