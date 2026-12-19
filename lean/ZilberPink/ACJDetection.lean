import ZilberPink.ACJSignal
import ZilberPink.ACFDetection

/-!
# Comparison using a prescribed marker reading

The graded test, restriction, transport and cold-row
exclusion are still arithmetic inputs. Finite packing applies
when the annihilating characters are long.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

open Filter

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

structure ReadingLaws (s h : ℕ → ℕ) (t : ℕ) (Δ T : Subgroups q) (g : ∀ i, Γ i) where
  left : Subgroups q → Prop
  right : Subgroups q → Prop
  restrict : ∀ X Y, (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ X i ≤ Y i) → left Y → left X
  reading : ReadingTest I F J s h t Δ left
  transport : left T → right (fun i => moved (A i) (g i) (T i))
  cold : ∀ (f : ℕ → ZVec q) (X : Subgroups q), Subpower I (fun i => height (f i)) (fun i => parameter q (s i)) →
    (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ (Δ i).map (test (f i)) ≤ multiples R (h i) ∧
      (X i).map (test (f i)) = multiples R (h i - s i)) → ¬ right X

def ReadingComparison : Prop :=
  ∀ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u →
    ∃ t M : ℕ, ∀ (s h : ℕ → ℕ) (N : ℕ), Tendsto s (I : Filter ℕ) atTop →
      (∀ᶠ i in (I : Filter ℕ), u i ≤ (parameter q (s i))^N ∧ (M+1)*s i ≤ h i ∧ h i ≤ N*s i) →
      Subpower I (fun i => (F i).weight) (fun i => parameter q (s i)) →
      ∀ (Δ T : Subgroups q) (g : ∀ i, Γ i),
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ Δ i ∧
          Δ i ≤ thick ((F i).space (J i)) (h i) ∧ (A i).Stable (Δ i)) →
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ T i ∧
          (orbit (A i) (T i)).Finite ∧ (orbit (A i) (T i)).ncard ≤ 2^(q^2*s i)) →
        Nonempty (ReadingLaws I A F J s h t Δ T g)

variable {I u A F J} {s h : ℕ → ℕ} {t : ℕ} {Δ T : Subgroups q} {g : ∀ i, Γ i}

def ReadingLaws.markers (H : ReadingLaws I A F J s h t Δ T g) :
    MarkerLaws I A F J s h t Δ T g :=
  ⟨H.left,H.right,H.restrict,H.reading.hot,H.transport,H.cold⟩

theorem ReadingComparison.markers (hc : ReadingComparison I u A) : MarkerComparison I u A := by
  intro F J hF
  obtain ⟨t,M,ht⟩ := hc F J hF
  exact ⟨t,M,fun s h N hs hh hw Δ T g hd he => (ht s h N hs hh hw Δ T g hd he).map ReadingLaws.markers⟩

theorem raised_detection_of_readings
    (hc : ∀ w, Tendsto w (I : Filter ℕ) atTop → Subpower I u w → ReadingComparison I w A) :
    DetectionAtRaisedScales I u A :=
  raised_detection_of_markers fun w hw hs => (hc w hw hs).markers

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
