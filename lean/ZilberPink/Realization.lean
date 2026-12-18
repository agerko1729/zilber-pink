import ZilberPink.Cover
import ZilberPink.Graph
import ZilberPink.Filtered
import ZilberPink.Reduction

/-!
# Geometric sufficient conditions for the reduction (§§8–9)

This file treats a finite group cover, the closure of a locally closed
graph and a compatible filtered projection. Existence of a realization
of a given variation with these properties is a separate problem.
-/

namespace ZilberPink

open Module Set Topology TopologicalSpace

namespace Filtered

/-- The dimensions for two nested subvarieties, computed in a common
marking. The two smaller ranks are computed after projection. -/
def ProjectionRanks (b₁ b₂ a₁ a₂ : ℤ) : Prop :=
  ∃ (m n : ℕ) (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    (F U W : Submodule ℂ (Fin m → ℂ)) (G : Submodule ℂ (Fin n → ℂ)),
    U ≤ W ∧ Strict f F G U ∧ Strict f F G W ∧
      rank F U = b₁ ∧ rank F W = b₂ ∧ rank G (U.map f) = a₁ ∧ rank G (W.map f) = a₂

theorem ProjectionRanks.increment {b₁ b₂ a₁ a₂ : ℤ} (h : ProjectionRanks b₁ b₂ a₁ a₂) :
    b₁ - a₁ ≤ b₂ - a₂ := by
  obtain ⟨_, _, _, _, _, _, _, hle, hx, hy, rfl, rfl, rfl, rfl⟩ := h
  exact increment_mono hle hx hy

end Filtered

namespace Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Generic Lie algebras in a single marking, with orbit ranks computed
using the same filtration step. The filtration may be taken at a point of
the smaller subvariety when the larger orbit dimension persists there. -/
def CompatibleRanks (Z Y : Subvariety X) : Prop :=
  ∃ F U W : Submodule ℂ (Mat r), U ≤ W ∧
    finrank ℂ U = V.data.g Z ∧ finrank ℂ W = V.data.g Y ∧
    Filtered.rank F U = V.data.a Z ∧ Filtered.rank F W = V.data.a Y

theorem domain_eq_of_compatible {Z Y : Subvariety X} (h : CompatibleRanks V Z Y)
    (hg : V.data.g Z = V.data.g Y) : V.data.a Z = V.data.a Y := by
  obtain ⟨F, U, W, hle, hU, hW, ha, hb⟩ := h
  have he := Submodule.eq_of_le_of_finrank_eq hle (hU.trans (hg.trans hW.symm))
  rw [← ha, ← hb, he]

variable {C D B K : Type} [TopologicalSpace C] [NoetherianSpace C] [TopologicalSpace B]
  [Group K] [Finite K] [MulAction K C] [ContinuousConstSMul K C]

/-- Construct an ambient reduction using a continuous closed surjection
whose fibers are transitive under a finite group. The dimensions on the
graph, the strict filtered projections, the family laws, the component
bounds and the arithmetic comparison still have to be supplied. -/
noncomputable def fromCover (A : Set X) (hA : IsClosed A)
    (f : C → X) (hc : Continuous f) (hk : IsClosedMap f) (hs : Function.Surjective f)
    (ho : ∀ x y, f x = f y → ∃ g : K, g • x = y)
    (i : C → B) (hi : IsEmbedding i) (hl : IsLocallyClosed (range i))
    (G : FiberPower.Family D B) (b : D)
    (he : G.fiber b = Graph.loci (closure (i '' (f ⁻¹' A))))
    (hd : ∀ Z ∈ inside (f ⁻¹' A), G.dimB (Graph.embedding hi Z) = sdim Z)
    (c : ℤ)
    (hp : ∀ Z ∈ inside (f ⁻¹' A), ∀ Y ∈ inside (f ⁻¹' A), Z < Y →
      Filtered.ProjectionRanks (G.aB (Graph.embedding hi Z)) (G.aB (Graph.embedding hi Y))
        (V.data.a (Cover.q f hc hk Z) - c) (V.data.a (Cover.q f hc hk Y) - c))
    (laws : FiberPower.Laws G)
    (comp : ∀ j ≤ G.t, ∀ Y ∈ G.power (j + 1), ∃ m : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ m)
    (T : Chow.Presentation (FiberPower.Points D B))
    (B₀ H : Set (FiberPower.Points D B) → ℕ)
    (hT : Chow.Estimates T G.a G.dim (G.power (G.t + 1)) B₀ H) :
    AmbientReduction V.data.e (inside A) where
  Lift := Subvariety C
  above := inside (f ⁻¹' A)
  q := Cover.q f hc hk
  cover := Cover.image_inside f hc hk hs A
  strict _ _ _ _ h := Cover.strictMono f hc hk ho h
  D := D
  B := B
  G := G
  b := b
  graph := Graph.embedding hi
  lands := by rw [he]; exact Graph.lands hi _
  upward := by rw [he]; exact Graph.upward hi hl (hA.preimage hc)
  moving Z := V.data.a (Cover.q f hc hk Z) - c - sdim Z
  c := c
  residual Z := G.aB (Graph.embedding hi Z) - (V.data.a (Cover.q f hc hk Z) - c)
  inactive Z _ := by
    change V.data.a _ - sdim (Cover.q f hc hk Z) = _
    rw [Cover.sdim_eq f hc hk ho]
    omega
  projection Z hZ := by
    unfold FiberPower.Family.fiberDefect
    rw [hd Z hZ]
    omega
  inc Z hZ Y hY h := (hp Z hZ Y hY h).increment
  laws := laws
  components := comp
  presentation := T
  cost := B₀
  basisCost := H
  estimates := hT

end Coordinates
end ZilberPink
