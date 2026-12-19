import ZilberPink.ABWRescale
import ZilberPink.ABWOrbit

/-!
# The orbit estimate at polynomial input size

Invariant-subspace detection is needed at raised scales
where the original parameters are subpower. The output
bounds both the frame and the index by one fixed power
of the original scale along the ultrafilter.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

def DetectionAtRaisedScales : Prop :=
  ∀ w : ℕ → ℕ, Tendsto w (I : Filter ℕ) atTop → Subpower I u w →
    ∃ m : ℕ → ℕ, (∀ᶠ i in (I : Filter ℕ), w i ≤ 2^(m i)) ∧ InvariantDetection I w m A

variable {I u A}

theorem DetectionAtRaisedScales.polynomial_estimate (h : DetectionAtRaisedScales I u A)
    (hu : Tendsto u (I : Filter ℕ) atTop) {f : ℕ → ZVec q} {d : ℕ}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : ∀ᶠ i in (I : Filter ℕ), height (f i) ≤ (u i)^d) :
    ∃ t : ℕ, ∀ᶠ i in (I : Filter ℕ), 0 < (A i).saturatedIndex ∧ (A i).saturatedIndex ≤ (u i)^t ∧
      ∃ F : Frame q, F.weight ≤ (u i)^t ∧ ∃ J, OrbitBasis (A i) F J := by
  let P (i H : ℕ) := 0 < (A i).saturatedIndex ∧ (A i).saturatedIndex ≤ H ∧
    ∃ F : Frame q, F.weight ≤ H ∧ ∃ J, OrbitBasis (A i) F J
  have hh (w : ℕ → ℕ) (hw : Tendsto w (I : Filter ℕ) atTop) (huw : Subpower I u w) :
      ∃ a : ℕ → ℕ, Subpower I a w ∧ ∀ᶠ i in (I : Filter ℕ), P i (a i) := by
    obtain ⟨b,hb,hd⟩ := h w hw huw
    obtain ⟨hi,F,J,hF,hj⟩ := hd.orbit_estimate hw hb he (subpower_of_le (huw.pow d) hf)
    refine ⟨_,hi.max hF,?_⟩
    filter_upwards [hj] with i hji
    exact ⟨hji.1,le_max_left _ _,F i,le_max_right _ _,J i,hji.2⟩
  obtain ⟨t,ht⟩ := polynomial_of_rescaling hu P hh
  refine ⟨t,?_⟩
  filter_upwards [ht] with i hi
  obtain ⟨H,hH,h₁,h₂,F,hF,J,hJ⟩ := hi
  exact ⟨h₁,h₂.trans hH,F,hF.trans hH,J,hJ⟩

end ShortRows

end
end ZilberPink.DyadicOrbit
