import ZilberPink.ACMControl

/-!
# The scalar projection excludes a hot subgroup

The measurement inputs let a short row compare costs and
bound the entropy loss of any product factor on its label
quotient. When the wire image consists of the initial
digits, a constant factor forces a positive loss.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

namespace Packet

open Readings Filter
open scoped Topology

variable {q : ℕ} (I : Ultrafilter ℕ) (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))
    (s h b : ℕ → ℕ) (t : ℕ) (Δ : Subgroups q)

abbrev Images := ℕ → Submodule R R

def rowImage (f : ℕ → ZVec q) (X : Subgroups q) : Images := fun i => (X i).map (test (f i))

structure Target (right : Cost q) where
  copies : ℕ → ℕ
  positive : ∀ᶠ i in (I : Filter ℕ), 0 < copies i
  choices : ∀ i, Fin (copies i) → ℕ
  unread : ∀ᶠ i in (I : Filter ℕ), ∀ j, 2^(s i) ∣ choices i j ∧ choices i j ∣ 2^(h i)
  scalar : Images → ℕ → ℝ
  project : ∀ (f : ℕ → ZVec q) (X : Subgroups q), Subpower I (fun i => height (f i)) (fun i => parameter q (s i)) →
    (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ (Δ i).map (test (f i)) ≤ multiples R (h i)) →
    Controlled I (scalar (rowImage f X)) (right X)
  grade : ∀ (D : Images) (j : ℕ → ℕ)
    (c : ∀ i, Scalar.Copies (j i) (copies i) → Scalar.Copies (j i) (copies i)),
    (∀ᶠ i in (I : Filter ℕ), Scalar.QuotientReading (copies i) (h i) (choices i) (D i) (c i)) →
    Controlled I (fun i => loss (c i) / scale q s copies i) (scalar D)

variable {I s h Δ} {right : Cost q}

theorem Target.initial (H : Target I s h Δ right) (hs : Tendsto s (I : Filter ℕ) atTop)
    (hh : ∀ᶠ i in (I : Filter ℕ), s i ≤ h i) {D : Images}
    (hD : ∀ᶠ i in (I : Filter ℕ), D i = multiples R (h i - s i)) : ¬ Vanishes I (H.scalar D) := by
  let c (i : ℕ) (_ : Scalar.Copies (s i) (H.copies i)) : Scalar.Copies (s i) (H.copies i) := 0
  have hw : ∀ᶠ i in (I : Filter ℕ), Scalar.QuotientReading (H.copies i) (h i) (H.choices i) (D i) (c i) := by
    filter_upwards [hh,H.unread,hD] with i hi hu hd
    rw [hd]
    exact Scalar.quotient_const _ hi fun k => (hu k).1
  have he : ∀ᶠ i in (I : Filter ℕ), loss (c i) / scale q s H.copies i = (2*(q:ℝ)^2+1)⁻¹ := by
    filter_upwards [hs.eventually (eventually_gt_atTop 0),H.positive] with i hi hb
    exact Scalar.loss_initial _ hb hi
  intro hv
  exact not_vanishes_of_const (by positivity) he ((H.grade D s c hw).vanishes hv)

theorem Target.cold (H : Target I s h Δ right) (hs : Tendsto s (I : Filter ℕ) atTop)
    (hh : ∀ᶠ i in (I : Filter ℕ), s i ≤ h i) (f : ℕ → ZVec q) (X : Subgroups q)
    (hf : Subpower I (fun i => height (f i)) (fun i => parameter q (s i)))
    (hX : ∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ (Δ i).map (test (f i)) ≤ multiples R (h i) ∧
      (X i).map (test (f i)) = multiples R (h i - s i)) : ¬ Vanishes I (right X) := by
  have hp := H.project f X hf (hX.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
  exact fun hx => H.initial hs hh (D := rowImage f X) (hX.mono fun _ hi => hi.2.2) (hp.vanishes hx)

end Packet

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
