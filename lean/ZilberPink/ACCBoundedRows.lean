import ZilberPink.ACCRowDescent
import ZilberPink.ACCIndex

/-!
# Bounds for complex evaluation rows on varying groups

The arithmetic hypotheses are detection and equality
of integral equations in the specified degree.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

open ShortRows Filter
open scoped Topology

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] {r d : ℕ} {I : Ultrafilter ℕ} {u m : ℕ → ℕ}
    {τ : ∀ i, Γ i →* Matrix (Fin r) (Fin r) R}

open Coordinates

variable {G : ℕ → Set (Mat r)}

theorem boundedRows_of_detection (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i))
    (hd : InvariantDetection I u m (fun i => coefficientAction (τ i) d))
    (hg : ∀ᶠ i in (I : Filter ℕ), RationalGroup (G i)) (he : ∀ᶠ i in (I : Filter ℕ), EquationsAgree (τ i) d (G i)) :
    ∃ H : ℕ → ℕ, Subpower I H u ∧ ∀ᶠ i in (I : Filter ℕ), BoundedRows (G i) d (H i) := by
  obtain ⟨F,J,hF,hJ⟩ := coefficient_basis_of_detection hu hm hd
  refine ⟨_,hF,?_⟩
  filter_upwards [hg,he,hJ] with i hgi hei hji
  exact boundedRows_of_orbitBasis hji hgi hei

theorem polynomial_rows_of_detection (hu : Tendsto u (I : Filter ℕ) atTop)
    (hd : DetectionAtRaisedScales I u (fun i => coefficientAction (τ i) d))
    (hg : ∀ᶠ i in (I : Filter ℕ), RationalGroup (G i)) (he : ∀ᶠ i in (I : Filter ℕ), EquationsAgree (τ i) d (G i)) :
    ∃ t : ℕ, ∀ᶠ i in (I : Filter ℕ), BoundedRows (G i) d ((u i)^t) := by
  obtain ⟨t,ht⟩ := polynomial_index_of_detection hu hd
  refine ⟨t,?_⟩
  filter_upwards [hg,he,ht] with i hgi hei hti
  obtain ⟨F,hF,J,hJ⟩ := hti.2.2
  exact (boundedRows_of_orbitBasis hJ hgi hei).mono hF

end MatrixRows

end
end ZilberPink.DyadicOrbit
