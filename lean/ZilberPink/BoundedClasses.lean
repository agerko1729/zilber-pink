import ZilberPink.HodgeLocus
import ZilberPink.DetectorTransport

/-!
# What is needed from algebraicity of bounded Hodge classes

Cattani–Deligne–Kaplan, *On the locus of Hodge classes*, Theorem 1.1
and the proof of Corollary 1.3, use the space of pairs over the base.
Here we formulate a sufficient consequence in lattice markings and
prove the deduction for any selection invariant under chart changes.
The existence of the finite cover with closed projections is a premise.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) (K : ℕ)

/-- A representative of an integral class of first index zero in one
flat marking. Used only for variations of weight zero. -/
structure BoundedClass where
  x : X
  chart : X
  mem : x ∈ V.patch chart
  v : Vec r
  integral : Tensor.IntegralVec v
  hodge : v ∈ piece V.label (V.H chart x) 0
  bound : (pairing (V.Q chart) v v).re ≤ (K : ℝ)

/-- Keep flat coordinates in a common chart, or change the marking
at the same point. Repeated moves suffice for a locally constant test. -/
def ClassStep (p q : V.BoundedClass K) : Prop :=
  (p.chart = q.chart ∧ p.v = q.v) ∨
  (p.x = q.x ∧ ((V.change q.chart p.chart p.x).map (Int.castRingHom ℂ)).mulVec p.v = q.v)

/-- In weight zero, the required consequence of bounded Hodge locus
algebraicity and finiteness over the base, including connectedness in
the classical topology of each component used in the finite cover. -/
def HasBoundedComponents : Prop :=
  ∀ K : ℕ, ∃ F : Finset (Set (V.BoundedClass K)),
    (∀ p, ∃ C ∈ F, p ∈ C) ∧
    (∀ C ∈ F, IsClosed (BoundedClass.x '' C) ∧
      ∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (V.ClassStep K) p q)

/-- A transition-invariant selection of classes has closed image. -/
theorem HasBoundedComponents.isClosed_image {V : Variation M r} {K : ℕ}
    (h : V.HasBoundedComponents) (A : Set (V.BoundedClass K))
    (ha : ∀ p q, V.ClassStep K p q → p ∈ A → q ∈ A) :
    IsClosed (BoundedClass.x '' A) := by
  classical
  obtain ⟨F, hc, hF⟩ := h K
  let G := F.filter (· ⊆ A)
  have eq : BoundedClass.x '' A = ⋃ C ∈ G, BoundedClass.x '' C := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨C, hC, hpc⟩ := hc p
      have hs : C ⊆ A := by
        intro q hq
        have hr := (hF C hC).2 p hpc q hq
        clear hq
        induction hr with
        | refl => exact hp
        | tail _ ht ih => exact ha _ _ ht ih
      exact ⟨C, Finset.mem_filter.mpr ⟨hC, hs⟩, p, hpc, rfl⟩
    · rintro ⟨C, hC, p, hp, rfl⟩
      exact ⟨p, (Finset.mem_filter.mp hC).2 hp, rfl⟩
  rw [eq]
  exact isClosed_biUnion_finset (fun C hC => (hF C (Finset.mem_filter.mp hC).1).1)

end ZilberPink.Coordinates.Variation
