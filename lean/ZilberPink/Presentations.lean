import ZilberPink.AlgebraicTransport
import ZilberPink.BoundedPresentation
import ZilberPink.Components
import ZilberPink.DominatingModel
import ZilberPink.GeometryDimensions
import ZilberPink.Main

/-!
# Sufficient geometric presentations for the conditional conclusion

The class-space hypothesis refers only to weight-zero variations.
Ambient realizations are needed only on irreducible inputs. Local
branch comparisons are needed only for certain strict inclusions.
None of the existence statements below is a Lean axiom.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
variable {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

namespace Variation

/-- We can omit branch estimates for a pair when both inequalities
already follow from the source dimensions and the period rank. -/
def RemainingBranches : Prop :=
  ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z < Y →
    (2 ≤ sdim Y - sdim Z ∨ (2 ≤ sdim Y ∧ V.data.p Y < sdim Y)) →
    ∃ (C : ConnectedPlotCover (Z : Set X)) (j : C.index) (O : Set (C.chart j).U),
      C.Analytic M ∧ IsOpen O ∧ O.Nonempty ∧ ∀ t ∈ O,
        V.dimPointLie ((C.chart j).f t) = V.data.g Z →
        ∀ i, (C.chart j).f t ∈ V.patch i → Nonempty (V.LocalBounds Z Y i ((C.chart j).f t))

theorem remainingBranches_of_localBounds (h : V.HasLocalBounds) : V.RemainingBranches :=
  fun Z Y hs hle _ => h Z Y hs hle.le

theorem geometry_of_remainingBranches (hs : M.Smooth)
    (hcover : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hv : V.ClosedTransported) (hb : V.RemainingBranches) : Geometry V := by
  have h (Z Y : Subvariety X) (hz : Z ∈ V.data.special) (hzy : Z < Y)
      (hd : 2 ≤ sdim Y - sdim Z ∨ (2 ≤ sdim Y ∧ V.data.p Y < sdim Y)) :
      ∃ i x, V.Isolated Z i x ∧ Nonempty (V.LocalBounds Z Y i x) := by
    obtain ⟨C, j, O, ha, ho, hne, hL⟩ := hb Z Y hz hzy hd
    obtain ⟨t, ⟨i, hx⟩, ht⟩ := (V.dense_isolated hz hv C ha j).exists_mem_open ho hne
    exact ⟨i, _, hx, hL t ht hx.2.2.1 i hx.2.1⟩
  apply V.geometry_of_remaining_bounds hs hcover
  · intro Z Y hz hzy hdim hp
    obtain ⟨_, _, hx, ⟨L⟩⟩ := h Z Y hz hzy (Or.inr ⟨hdim, hp⟩)
    exact V.fiber_of_isolated hx L
  · intro Z Y hz hzy hdim
    obtain ⟨_, _, hx, ⟨L⟩⟩ := h Z Y hz hzy (Or.inl hdim)
    exact V.codim_of_isolated hx L

end Variation

/-- Four sufficient inputs, all quantified over the given base.
The last one contains the arithmetic estimates of Section 8. -/
structure Presentations (M : ProjectiveModel X n) : Prop where
  domination : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X))
  classes : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation
  branches : ∀ (s : ℕ) (W : Variation M s), W.RemainingBranches
  ambient : ∀ (s : ℕ) (W : Variation M s) (Y : Subvariety X),
    Nonempty (AmbientReduction W.data.e (inside (Y : Set X)))

theorem conclusion_of_presentations (hs : M.Smooth) (h : Presentations M)
    (A : Set X) (ha : IsClosed A) : LocusConclusion V.data A := by
  have hcover (Y : Subvariety X) : AnalyticCover M (Y : Set X) := by
    obtain ⟨D⟩ := h.domination Y
    exact D.analyticCover
  have hc := V.closedTransported_of_weight_zero
    (fun s W hw => (h.classes s W hw).hasBoundedComponents)
  have hg := V.geometry_of_remainingBranches hs hcover hc (h.branches r V)
  exact conclusion_of_component_reductions V hs hg (h.ambient r V) A ha

/-- Conditional on existence of the four presentations.
The quantified premise has no general proof here. -/
theorem strongFiniteness_of_presentations
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth → Presentations M) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A ha
  exact conclusion_of_presentations V hs (h X n M hs) A ha

end ZilberPink.Coordinates
