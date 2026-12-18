import ZilberPink.Conjecture
import ZilberPink.FiberPower
import ZilberPink.Chow
import ZilberPink.Transfer

/-!
# Composition of the finiteness arguments

An ambient reduction specifies the data this part of the proof needs.
Constructing it from an arbitrary variation is open. The comparison
concerns the algebraic power of the family.
-/

namespace ZilberPink

open Set

/-- If all eligible strict enlargements stay in the smaller class
(e.g. closures meeting an open), optimality restricts exactly. -/
theorem optima_of_upward {α : Type*} [PartialOrder α] {U W : Set α}
    (d : α → ℤ) (hle : U ⊆ W) (hup : ∀ x ∈ U, ∀ y ∈ W, x < y → y ∈ U) :
    optima d U = optima d W ∩ U := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    exact ⟨⟨hle hx, fun y hy hxy => hd y (hup x hx y hy hxy) hxy⟩, hx⟩
  · rintro ⟨⟨_, hd⟩, hx⟩
    exact ⟨hx, fun y hy hxy => hd y (hle hy) hxy⟩

variable {α : Type} [PartialOrder α]

/-- Data on a cover and a graph in one fiber of a family. There is
no finiteness hypothesis on the optima of the input or of the fiber. -/
structure AmbientReduction (d : α → ℤ) (U : Set α) where
  /-- Irreducible subvarieties on the covering space. -/
  Lift : Type
  [orderLift : PartialOrder Lift]
  /-- Those above the selected input. -/
  above : Set Lift
  /-- Projection of subvarieties along the finite cover. -/
  q : Lift → α
  cover : q '' above = U
  strict : ∀ x ∈ above, ∀ y ∈ above, x < y → q x < q y
  /-- Parameter space. -/
  D : Type
  /-- Ambient space. -/
  B : Type
  /-- The family including its powers. -/
  G : FiberPower.Family D B
  /-- Parameter of the graph, possibly transcendental. -/
  b : D
  /-- Take the closure of the graph of an irreducible subvariety. -/
  graph : Lift ↪o Set B
  lands : graph '' above ⊆ G.fiber b
  upward : ∀ x ∈ graph '' above, ∀ y ∈ G.fiber b, x < y → y ∈ graph '' above
  /-- Defect of the moving and interacting factors together. -/
  moving : Lift → ℤ
  /-- Inactive constant term. -/
  c : ℤ
  /-- Dimension lost under projection to a Hodge subquotient. -/
  residual : Lift → ℤ
  inactive : ∀ x ∈ above, d (q x) = moving x + c
  projection : ∀ x ∈ above, G.fiberDefect (graph x) = moving x + residual x
  inc : ∀ x ∈ above, ∀ y ∈ above, x < y → residual x ≤ residual y
  laws : FiberPower.Laws G
  components : ∀ i ≤ G.t, ∀ Y ∈ G.power (i + 1), ∃ n : ℕ, ∀ u,
    (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ n
  /-- Fixed projective coordinates for the top power. -/
  presentation : Chow.Presentation (FiberPower.Points D B)
  /-- Complexity controlling polynomial descriptions. -/
  cost : Set (FiberPower.Points D B) → ℕ
  /-- Size of the auxiliary basis in the chosen marking. -/
  basisCost : Set (FiberPower.Points D B) → ℕ
  estimates : Chow.Estimates presentation G.a G.dim (G.power (G.t + 1)) cost basisCost

attribute [instance] AmbientReduction.orderLift

theorem AmbientReduction.finite {d : α → ℤ} {U : Set α} (h : AmbientReduction d U) :
    (optima d U).Finite := by
  obtain ⟨_, hb⟩ :=
    FiberPower.uniform_fiber_optima h.laws h.estimates.comparison.finite h.components
  apply finite_optima_of_realization h.q h.graph d h.G.fiberDefect h.moving h.residual h.c
    h.cover h.strict h.inactive h.projection h.inc
  rw [optima_of_upward _ h.lands h.upward]
  exact (hb h.b).1.subset inter_subset_left

namespace Coordinates

/-- What is still required for each smooth integral variation. -/
structure Obligations {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) : Prop where
  geometry : Geometry V
  ambient : ∀ A : Set X, IsClosed A → Nonempty (AmbientReduction V.data.e (inside A))

/-- Conditional theorem for an individual variation. -/
theorem conclusion_of_obligations {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth) (h : Obligations V) (A : Set X) (hc : IsClosed A) :
    LocusConclusion V.data A := by
  obtain ⟨hS⟩ := h.ambient Set.univ isClosed_univ
  obtain ⟨hA⟩ := h.ambient A hc
  have hs' : inside (Set.univ : Set X) = Set.univ := by ext; simp [inside]
  exact conclusion_of_two_inputs V hs h.geometry A (hs' ▸ hS.finite) hA.finite

/-- Full quantifiers and the outstanding hypotheses. This is an implication.
The premise has no proof for general variations in this project. -/
theorem strongFiniteness_of_obligations
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth →
      ∀ (r : ℕ) (V : Variation M r), Obligations V) :
    StrongFiniteness := by
  intro X _ _ n M hs r V A hc
  exact conclusion_of_obligations V hs (h X n M hs r V) A hc

end Coordinates
end ZilberPink
