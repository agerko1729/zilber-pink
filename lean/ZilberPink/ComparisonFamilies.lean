import ZilberPink.OptimalArithmeticPower
import ZilberPink.Presentations

/-!
# From graph comparisons to the coordinate target

The arithmetic variation belongs to a power of an auxiliary
family. No arithmetic descent of the optima of the original
variation is asserted. Graph estimates concern only optima
of the high power. The cover, family laws, arithmetic
realization and geometric hypotheses are still required.
-/

namespace ZilberPink.Coordinates

open Set Topology TopologicalSpace

variable {D B : Type} (G : FiberPower.Family D B)

/-- Realize the high power by an arithmetic input on a fixed
smooth ambient base with its own single-weight variation. -/
structure ArithmeticPower where
  X : Type
  [top : TopologicalSpace X]
  [irr : IrreducibleSpace X]
  n : ℕ
  r : ℕ
  M : ProjectiveModel X n
  smooth : M.Smooth
  stable : M.StableOverAlgebraics
  W : Variation M r
  A : Set X
  coordinates : PowerCoordinates (FiberPower.Points D B) X A
  loci : coordinates.pull '' inside A = G.power (G.t + 1)
  orbit : ∀ Z ∈ inside A, G.a (coordinates.pull Z) = W.data.a Z
  dim : ∀ Z ∈ inside A, G.dim (coordinates.pull Z) = sdim Z
  cost : Subvariety X → ℕ
  basisCost : Subvariety X → ℕ
  graphs : W.OptimalGraphEstimates stable A cost basisCost

attribute [instance] ArithmeticPower.top ArithmeticPower.irr

variable {G}

theorem ArithmeticPower.uniform (e : ArithmeticPower G) (laws : FiberPower.Laws G)
    (comp : ∀ j ≤ G.t, ∀ Y ∈ G.power (j + 1), ∃ m : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ m) :
    ∃ m : ℕ, ∀ b : D, (optima G.fiberDefect (G.fiber b)).Finite ∧
      (optima G.fiberDefect (G.fiber b)).ncard ≤ m :=
  uniform_optima_of_optimal_graphs laws comp e.coordinates e.loci e.orbit e.dim e.graphs e.smooth

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- A finite group cover and a locally closed graph over one
parameter. The constant c is the fixed contribution to the
orbit dimension. Strict projections account for the remainder. -/
structure ComparisonFamily (A : Set X) where
  C : Type
  [tc : TopologicalSpace C]
  [noetherian : NoetherianSpace C]
  K : Type
  [group : Group K]
  [fin : Finite K]
  [action : MulAction K C]
  [cont : ContinuousConstSMul K C]
  f : C → X
  continuous : Continuous f
  closed : IsClosedMap f
  onto : Function.Surjective f
  orbits : ∀ x y, f x = f y → ∃ g : K, g • x = y
  D : Type
  B : Type
  [tb : TopologicalSpace B]
  i : C → B
  embedding : IsEmbedding i
  localClosed : IsLocallyClosed (range i)
  family : FiberPower.Family D B
  b : D
  fiber : family.fiber b = Graph.loci (closure (i '' (f ⁻¹' A)))
  dim : ∀ Z ∈ inside (f ⁻¹' A), family.dimB (Graph.embedding embedding Z) = sdim Z
  c : ℤ
  projection : ∀ Z ∈ inside (f ⁻¹' A), ∀ Y ∈ inside (f ⁻¹' A), Z < Y →
    Filtered.ProjectionRanks (family.aB (Graph.embedding embedding Z))
      (family.aB (Graph.embedding embedding Y))
      (V.data.a (Cover.q f continuous closed Z) - c)
      (V.data.a (Cover.q f continuous closed Y) - c)
  laws : FiberPower.Laws family
  components : ∀ j ≤ family.t, ∀ Y ∈ family.power (j + 1), ∃ m : ℕ, ∀ u,
    (family.components Y u).Finite ∧ (family.components Y u).ncard ≤ m
  power : ArithmeticPower family

attribute [instance] ComparisonFamily.tc ComparisonFamily.noetherian ComparisonFamily.group
  ComparisonFamily.fin ComparisonFamily.action ComparisonFamily.cont ComparisonFamily.tb

theorem ComparisonFamily.ambient {A : Set X} (hA : IsClosed A) (e : ComparisonFamily V A) :
    Nonempty (AmbientReduction V.data.e (inside A)) := by
  let w := e.power
  let T := w.coordinates.presentation w.M
  have he := w.coordinates.estimates_of_optimal_graphs w.graphs w.smooth
    w.loci w.orbit w.dim (fun _ => 0)
  exact ⟨fromCover V A hA e.f e.continuous e.closed e.onto e.orbits e.i e.embedding
    e.localClosed e.family e.b e.fiber e.dim e.c e.projection e.laws e.components
    T (Chow.heightCost T) (fun _ => 0) he⟩

/-- Explicit geometric tasks on the original base. -/
structure ComparisonPresentations (M : ProjectiveModel X n) : Prop where
  domination : ∀ Y : Subvariety X, Nonempty (DominatingModel M (Y : Set X))
  classes : ∀ (s : ℕ) (W : Variation M s), W.weight = 0 → W.HasBoundedPresentation
  branches : ∀ (s : ℕ) (W : Variation M s), W.RemainingBranches
  families : ∀ (s : ℕ) (W : Variation M s) (Y : Subvariety X),
    Nonempty (ComparisonFamily W (Y : Set X))

theorem ComparisonPresentations.presentations (h : ComparisonPresentations M) : Presentations M := by
  refine ⟨h.domination, h.classes, h.branches, fun s W Y => ?_⟩
  obtain ⟨e⟩ := h.families s W Y
  exact ComparisonFamily.ambient W Y.isClosed e

/-- Conditional on existence of the comparison presentations.
The universal premise has no proof in this library. -/
theorem strongFiniteness_of_comparisonPresentations
    (h : ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X]
      (n : ℕ) (M : ProjectiveModel X n), M.Smooth → ComparisonPresentations M) :
    StrongFiniteness :=
  strongFiniteness_of_presentations fun X _ _ n M hs => (h X n M hs).presentations

end ZilberPink.Coordinates
