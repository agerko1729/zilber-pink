import ZilberPink.FATorus
import ZilberPink.FMFixed

/-!
# Two consequences of the fixed part theorem

Only weight zero is needed for the monodromy splitting. Both
consequences follow from the maximum principle on compact
bases. On other bases they are explicit hypotheses.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- The Hodge torus preserves the space of fixed vectors.
Finite monodromy forces period rank zero. -/
structure FixedPart : Prop where
  fixed : ∀ {r : ℕ} (V : Variation M r), V.weight = 0 → ∀ {z : X} {v : Vec r},
    (∀ e ∈ V.monodromyGroup z, e.l.mulVec v = v) →
    ∀ e ∈ V.monodromyGroup z, ∀ t : ℂ,
      e.l.mulVec ((torusOperator V.weight V.label (V.H z z) t).mulVec v) =
        (torusOperator V.weight V.label (V.H z z) t).mulVec v
  finite : ∀ {r : ℕ} (V : Variation M r), V.weight = 0 → ∀ {z : X},
    (V.monodromyGroup z : Set (RationalChange r)).Finite → V.data.p (whole X) = 0

theorem fixedPart_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) : M.FixedPart := by
  constructor
  · intro r V _ z v hv e he t
    rw [V.monodromy_torusOperator hs hk (V.finiteOrbit_of_fixed hv) he t, hv e he]
  · intro r V _ z h
    exact V.period_eq_zero_of_finite_monodromy hs hk h

end ZilberPink.Coordinates.ProjectiveModel
