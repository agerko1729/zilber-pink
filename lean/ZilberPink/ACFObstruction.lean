import ZilberPink.ACFMarkers
import ZilberPink.ACFExposure

/-!
# A finite subgroup obstructing invariant-subspace detection

An obstruction records two translates of one marked
subgroup, a stable quotient, a lower bound on its
characters and an integral quotient row. These
properties are independent of any measurements.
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

structure Obstruction (t M : ℕ) where
  s : ℕ → ℕ
  h : ℕ → ℕ
  l : ℕ → ℕ
  N : ℕ
  Δ : Subgroups q
  T : Subgroups q
  g : ∀ i, Γ i
  row : ℕ → ZVec q
  grows : Tendsto s (I : Filter ℕ) atTop
  width : ∀ᶠ i in (I : Filter ℕ), u i ≤ (parameter q (s i))^N ∧ (M+1)*s i ≤ h i ∧ h i ≤ N*s i
  shortFrame : Subpower I (fun i => (F i).weight) (fun i => parameter q (s i))
  shortRow : Subpower I (fun i => height (row i)) (fun i => parameter q (s i))
  last : ∀ᶠ i in (I : Filter ℕ), LastDepth (A i) (F i) (J i) (l i)
  marking : ∀ i, l i+s i ≤ h i ∧ T i = band ((F i).space (J i)) (l i+s i) (h i)
  stable : ∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ Δ i ∧
    Δ i ≤ thick ((F i).space (J i)) (h i) ∧ (A i).Stable (Δ i)
  long : ∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (h i) →
    (parameter q (s i))^t < maxHeight f
  projection : ∀ᶠ i in (I : Filter ℕ), (Δ i).map (test (row i)) ≤ multiples R (h i) ∧
    (moved (A i) (g i) (T i)).map (test (row i)) = multiples R (h i - s i)

variable {I u A F J} {t M : ℕ}

namespace Obstruction

variable (W : Obstruction I u A F J t M)

theorem orbit_count : ∀ᶠ i in (I : Filter ℕ), multiples (Space q) (W.h i) ≤ W.T i ∧
    (orbit (A i) (W.T i)).Finite ∧ (orbit (A i) (W.T i)).ncard ≤ 2^(q^2 * W.s i) := by
  filter_upwards [W.last] with i hi
  rw [(W.marking i).2]
  exact ⟨le_sup_right,orbit_bound _ _ _ hi.stable (W.marking i).1⟩

theorem incompatible (L : MarkerLaws I A F J W.s W.h t W.Δ W.T W.g) : False := by
  have hh := L.hot W.long
  have he : L.left W.T := by
    refine L.restrict _ _ ?_ hh
    filter_upwards [] with i
    rw [(W.marking i).2]
    exact ⟨le_sup_right,band_le_thick _ _ _⟩
  refine L.cold W.row _ W.shortRow ?_ (L.transport he)
  filter_upwards [W.projection] with i hi
  refine ⟨?_,hi⟩
  rw [(W.marking i).2,moved_band]
  exact le_sup_right

end Obstruction

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
