import ZilberPink.BoundedPresentation
import ZilberPink.ProjectiveConnected

/-!
# Presenting the bounded classes on a quasi-projective model

The coordinate model of the class space supplies Noetherianity
and classical connectedness on each irreducible component.
The projection must be closed in the Zariski topology.
-/

namespace ZilberPink.Coordinates.Variation

open Set TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [tY : TopologicalSpace Y] {n r m K : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- A sufficient form of the algebraic space of bounded classes.
Its existence with these compatibility properties is an input. -/
theorem presentation_of_model (N : ProjectiveModel Y m) (π : V.BoundedClass K → Y)
    (q : Y → X) (hπ : Function.Surjective π) (hq : IsClosedMap q) (hb : ∀ p, q (π p) = p.x)
    (ht : ∀ p p', π p = π p' →
      ((V.change p'.chart p.chart p.x).map (Int.castRingHom ℂ)).mulVec p.v = p'.v)
    (hl : ∀ y, ∃ i u, N.Near y (fun z => ∃ p, π p = z ∧ p.chart = i ∧ p.v = u)) :
    Nonempty (V.BoundedPresentation K) := by
  refine ⟨⟨Y, tY, N.pointsTopology, q, π, hπ, hb, ht, ?_, N.noetherian, hq, ?_⟩⟩
  · intro y
    obtain ⟨i, u, h⟩ := hl y
    exact ⟨i, u, (N.eventually_point_iff y (fun z => ∃ p, π p = N.value z ∧ p.chart = i ∧ p.v = u)).mpr h⟩
  · intro Z hZ
    let S : Subvariety Y := ⟨Z, hZ.1, isClosed_of_mem_irreducibleComponents Z hZ⟩
    exact N.isPreconnected_subvariety S

end ZilberPink.Coordinates.Variation
