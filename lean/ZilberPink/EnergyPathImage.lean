import ZilberPink.EnergyPathOrbit

/-!
# Surjectivity on the reachable fiber of a covering

Every path ending over the marked basepoint in the
comparison covering can be lifted from the marked
point on the source covering.
-/

namespace ZilberPink.PathCover

open Set

variable {U Ω Y : Type*} [TopologicalSpace U] [TopologicalSpace Ω] [TopologicalSpace Y]
  {π : Ω → U} (hc : IsCoveringMap π) {σ : Y → U} (hσ : IsCoveringMap σ) {f : Ω → Y}
  (hf : Continuous f) (he : ∀ x, σ (f x) = π x)

include hc hσ hf he in
theorem image_reachedFiber (x : Ω) : f '' reachedFiber π x = reachedFiber σ (f x) := by
  let u : π ⁻¹' {π x} := ⟨x,rfl⟩
  let y : σ ⁻¹' {π x} := ⟨f x,he x⟩
  change f '' reachedFiber π u.val = reachedFiber σ y.val
  rw [← orbit_eq_reachedFiber hc u,← orbit_eq_reachedFiber hσ y]
  letI := basedFiberAction hc (π x)
  letI := basedFiberAction hσ (π x)
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,rfl⟩
    exact ⟨g • y,⟨g,rfl⟩,(monodromy_natural hc hσ hf he g.toPath u).symm⟩
  rintro ⟨_,⟨g,rfl⟩,rfl⟩
  exact ⟨(g • u).val,⟨g • u,⟨g,rfl⟩,rfl⟩,monodromy_natural hc hσ hf he g.toPath u⟩

end ZilberPink.PathCover
