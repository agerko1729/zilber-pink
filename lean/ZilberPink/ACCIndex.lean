import ZilberPink.ACCPresentation
import ZilberPink.ABWShift
import ZilberPink.ABWPolynomial

/-!
# An orbit index and a clearing shift on polynomial functions

The hypotheses concern the full monomial representation
of fixed degree. The index and the clearing conclusion
are on the actual restriction lattice, whose rank can vary.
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

theorem index_and_shift_of_detection (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i))
    (hd : InvariantDetection I u m (fun i => coefficientAction (τ i) d)) :
    Subpower I (fun i => (action (τ i) d).index) u ∧
      ∃ s : ℕ → ℕ, Tendsto (fun i => digits (u i) (s i)) (I : Filter ℕ) (𝓝 0) ∧
        ∀ᶠ i in (I : Filter ℕ), 0 < (action (τ i) d).index ∧
          (action (τ i) d).index ≤ 2^(s i * finrank R (lattice (τ i) d)) ∧ (action (τ i) d).Clears (s i) := by
  obtain ⟨_,_,D,_,hh,hi⟩ := (hd.detects hu).orbit_estimate hu hm (f := fun _ => Poly.initial r d)
    (Eventually.of_forall fun _ => rfl) (subpower_const hu _)
  refine ⟨by simpa only [index_coefficients] using hi,D.shift,(digits_tendsto_iff hu).mpr D.cost,?_⟩
  filter_upwards [hh,D.shift_lt hu hm,D.captures] with i hi' hji hci
  have hk := (presentation (τ i) d).killed hci ((le_saturation _).trans hi'.1.le)
  exact ⟨(index_coefficients (τ i) d).symm ▸ hi'.2.1,
    (action (τ i) d).index_le_of_killed (separates _ _) hji hk,
    (action (τ i) d).clearing_of_killed (separates _ _) hji hk⟩

theorem coefficient_basis_of_detection (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i))
    (hd : InvariantDetection I u m (fun i => coefficientAction (τ i) d)) :
    ∃ (F : ℕ → Frame (Poly.width r d)) (J : ℕ → Finset (Fin (Poly.width r d))),
      Subpower I (fun i => (F i).weight) u ∧ ∀ᶠ i in (I : Filter ℕ), OrbitBasis (coefficientAction (τ i) d) (F i) (J i) := by
  obtain ⟨_,F,J,hF,hJ⟩ := hd.orbit_estimate hu hm (f := fun _ => Poly.initial r d)
    (Eventually.of_forall fun _ => rfl) (subpower_const hu _)
  exact ⟨F,J,hF,hJ.mono fun _ hi => hi.2⟩

theorem polynomial_index_of_detection (hu : Tendsto u (I : Filter ℕ) atTop)
    (hd : DetectionAtRaisedScales I u (fun i => coefficientAction (τ i) d)) :
    ∃ t : ℕ, ∀ᶠ i in (I : Filter ℕ), 0 < (action (τ i) d).index ∧ (action (τ i) d).index ≤ (u i)^t ∧
      ∃ F : Frame (Poly.width r d), F.weight ≤ (u i)^t ∧ ∃ J, OrbitBasis (coefficientAction (τ i) d) F J := by
  have hf : ∀ᶠ i in (I : Filter ℕ), height (Poly.initial r d) ≤ (u i)^1 := by
    simpa using hu.eventually (eventually_ge_atTop (height (Poly.initial r d)))
  simpa only [index_coefficients] using hd.polynomial_estimate hu (f := fun _ => Poly.initial r d)
    (Eventually.of_forall fun _ => rfl) hf

end MatrixRows

end
end ZilberPink.DyadicOrbit
