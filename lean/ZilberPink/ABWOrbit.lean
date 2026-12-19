import ZilberPink.ABWFiniteBand
import ZilberPink.ABWSmallFrames
import ZilberPink.ABWDualFrame

/-!
# The orbit estimate from invariant-subspace detection

In the hypothesis, a stable finite subgroup is
specified by its inverse image under reduction. The
conclusion gives independent integral rows spanning
the saturation and bounds its index over the orbit.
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

def InvariantDetection : Prop :=
  ∀ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)) (Δ : ℕ → Submodule R (Space q)),
    Subpower I (fun i => (F i).weight) u →
    (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (m i) ≤ Δ i ∧
      Δ i ≤ (F i).space (J i) ⊔ multiples (Space q) (m i) ∧ (A i).Stable (Δ i)) →
    LongCharacters I u m F J Δ → ∀ᶠ i in (I : Filter ℕ), (A i).Stable ((F i).space (J i))

variable {I u m A}

theorem InvariantDetection.detects (h : InvariantDetection I u m A) (hu : Tendsto u (I : Filter ℕ) atTop) :
    Detects I u m A := by
  intro t _ D hD _
  obtain ⟨F,J,hF,he⟩ := small_frames hu D.small
  let Δ := fun i => (A i).delta (m i) (D.shift i)
  have hd : ∀ᶠ i in (I : Filter ℕ), multiples (Space q) (m i) ≤ Δ i ∧
      Δ i ≤ (F i).space (J i) ⊔ multiples (Space q) (m i) ∧ (A i).Stable (Δ i) := by
    filter_upwards [D.captures] with i hc
    refine ⟨le_sup_right,?_,(A i).stable_delta _ _⟩
    rw [he]
    exact ((A i).delta_le _ _ hc).trans (sup_le_sup_right (le_saturation _) _)
  simpa only [he] using h F J Δ hF hd (D.long_characters hD hu hF he)

def OrbitBasis {G : Type} [Group G] (a : Action G (Space q)) (F : Frame q) (J : Finset (Fin q)) : Prop :=
  F.space J = a.annihilator ∧ LinearIndependent R (F.complement J) ∧
    Submodule.span R (Set.range (F.complement J)) = saturation a.rows

theorem Detects.basis_and_index (h : Detects I u m A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) {f : ℕ → ZVec q}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : Subpower I (fun i => height (f i)) u) :
    Subpower I (fun i => (A i).saturatedIndex) u ∧
      ∃ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u ∧
        ∀ᶠ i in (I : Filter ℕ), 0 < (A i).saturatedIndex ∧ OrbitBasis (A i) (F i) (J i) := by
  obtain ⟨_,_,D,_,hd,hb⟩ := h.orbit_estimate hu hm he hf
  obtain ⟨F,J,hF,ht⟩ := small_frames hu D.small
  refine ⟨hb,F,J,hF,?_⟩
  filter_upwards [hd] with i hi
  have hh := (ht i).trans hi.1
  refine ⟨hi.2.1,hh,(F i).complement_independent _,?_⟩
  rw [Frame.complement_span,hh,(A i).saturation_rows]

theorem InvariantDetection.orbit_estimate (h : InvariantDetection I u m A) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i)) {f : ℕ → ZVec q}
    (he : ∀ᶠ i in (I : Filter ℕ), (A i).e = test (f i)) (hf : Subpower I (fun i => height (f i)) u) :
    Subpower I (fun i => (A i).saturatedIndex) u ∧
      ∃ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u ∧
        ∀ᶠ i in (I : Filter ℕ), 0 < (A i).saturatedIndex ∧ OrbitBasis (A i) (F i) (J i) :=
  (h.detects hu).basis_and_index hu hm he hf

end ShortRows

end
end ZilberPink.DyadicOrbit
