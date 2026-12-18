import ZilberPink.ComparisonFamilies
import ZilberPink.GenericIsolation
import ZilberPink.JointRanks

/-!
# Testing the local inequalities at regular points of the special locus

Use a smooth dominating model to choose a center with all three
generic ranks. Algebraicity of the transported loci isolates the
orbit there. Only the smaller subvariety needs to be smooth at
that center. The analytic branch of the larger one can be singular.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}

/-- The center can also avoid any given proper closed condition. -/
theorem exists_regular_isolated (R : DominatingModel M (Z : Set X))
    (ht : V.ClosedTransported) (hz : Z ∈ V.data.special)
    {E : Set X} (he : IsClosed E) (hne : ¬ (Z : Set X) ⊆ E) :
    ∃ x ∈ (Z : Set X), x ∉ E ∧ V.JointRanksAt Z x ∧
      ∀ i, x ∈ V.patch i → V.Isolated Z i x := by
  obtain ⟨A, hA, hn, ha⟩ := V.exists_closed_exceptional_isolated hz ht R.analyticCover
  have h : ¬ (Z : Set X) ⊆ E ∪ A := fun hsub =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2) E A he hA hsub).elim hne hn
  obtain ⟨x, hx, hout, hj⟩ := V.exists_joint_ranks_of_model R (he.union hA) h
  exact ⟨x, hx, fun h => hout (Or.inl h), hj, ha x hx (fun h => hout (Or.inr h)) hj.1⟩

/-- One marking suffices. The branch data are requested only at
isolated regular centers of maximal period rank on the smaller
variety. The excluded algebraic subset may depend on the pair. -/
def RegularBranchBounds : Prop :=
  ∀ Z Y : Subvariety X, Z ∈ V.data.special → Z < Y →
    (2 ≤ sdim Y - sdim Z ∨ (2 ≤ sdim Y ∧ V.data.p Y < sdim Y)) →
    ∃ E : Set X, IsClosed E ∧ ¬ (Z : Set X) ⊆ E ∧
      ∀ x ∈ (Z : Set X), x ∉ E → V.JointRanksAt Z x →
      (∀ i, x ∈ V.patch i → V.Isolated Z i x) →
      ∃ i, x ∈ V.patch i ∧ Nonempty (V.LocalBounds Z Y i x)

theorem geometry_of_regularBranches (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X)))
    (ht : V.ClosedTransported) (hb : V.RegularBranchBounds) : Geometry V := by
  have hcover (Y : Subvariety X) : AnalyticCover M (Y : Set X) := by
    obtain ⟨R⟩ := hd Y
    exact R.analyticCover
  have h (Z Y : Subvariety X) (hz : Z ∈ V.data.special) (hle : Z < Y)
      (hgap : 2 ≤ sdim Y - sdim Z ∨ (2 ≤ sdim Y ∧ V.data.p Y < sdim Y)) :
      sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z ∧ sdim Y - sdim Z ≤ V.data.a Y - V.data.a Z := by
    obtain ⟨R⟩ := hd Z
    obtain ⟨E, he, hne, hE⟩ := hb Z Y hz hle hgap
    obtain ⟨x, hx, hout, hj, hi⟩ := V.exists_regular_isolated R ht hz he hne
    obtain ⟨i, hix, ⟨L⟩⟩ := hE x hx hout hj hi
    exact ⟨V.fiber_of_isolated (hi i hix) L, V.codim_of_isolated (hi i hix) L⟩
  exact V.geometry_of_remaining_bounds hs hcover
    (fun Z Y hz hle hdim hp => (h Z Y hz hle (Or.inr ⟨hdim, hp⟩)).1)
    (fun Z Y hz hle hdim => (h Z Y hz hle (Or.inl hdim)).2)

/-- The closed-input conclusion follows for a given variation
under four explicit hypotheses. The last invokes the arithmetic
estimates on an auxiliary family. -/
theorem conclusion_of_regular_comparisons (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X)))
    (hc : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation)
    (hb : V.RegularBranchBounds)
    (hf : ∀ Y : Subvariety X, Nonempty (ComparisonFamily V (Y : Set X)))
    {A : Set X} (hA : IsClosed A) : LocusConclusion V.data A := by
  have ht := V.closedTransported_of_weight_zero (fun s W hw => (hc s W hw).hasBoundedComponents)
  have hg := V.geometry_of_regularBranches hs hd ht hb
  refine conclusion_of_component_reductions V hs hg ?_ A hA
  intro Y
  obtain ⟨P⟩ := hf Y
  exact ComparisonFamily.ambient V Y.isClosed P

end ZilberPink.Coordinates.Variation
