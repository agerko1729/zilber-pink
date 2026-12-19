import ZilberPink.ComplexPoints
import ZilberPink.FiniteProjection

/-!
# Fibers above an open set in a Noether normalization

Record the finite fibers, upper semicontinuity and
holomorphic sections needed for taking a maximum. All
statements about the fibers are relative to the indicated
principal open in affine space.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

structure NormalizationOpen (Y : Subvariety X) (d : ℕ) where
  p : MvPolynomial (Fin d) ℂ
  nonzero : p ≠ 0
  fiber : Vec d → Set X
  lands : ∀ t, fiber t ⊆ (Y : Set X)
  finite : ∀ t, (fiber t).Finite
  nonempty : ∀ t, MvPolynomial.eval t p ≠ 0 → (fiber t).Nonempty
  dense : M.value ⁻¹' (Y : Set X) ⊆ closure (M.value ⁻¹' {x | ∃ t, MvPolynomial.eval t p ≠ 0 ∧ x ∈ fiber t})
  upper : ∀ {t}, MvPolynomial.eval t p ≠ 0 → ∀ {P : X → Prop},
    (∀ x ∈ fiber t, M.Near x P) → ∀ᶠ v in 𝓝 t, ∀ y ∈ fiber v, P y
  lift : ∀ {t}, MvPolynomial.eval t p ≠ 0 → ∀ x ∈ fiber t, ∃ g : Vec d → X,
    g t = x ∧ M.Plot (fun w => g (t + w)) ∧ ContinuousAt (M.point ∘ g) t ∧ ∀ᶠ v in 𝓝 t, g v ∈ fiber v

end ZilberPink.Coordinates.ProjectiveModel
