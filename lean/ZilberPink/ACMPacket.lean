import ZilberPink.ACMSource
import ZilberPink.ACMTarget

/-!
# The two measurements for a translated subgroup

The costs may be computed in different packets. Comparison
is required only at the marked subgroup and its translate.
Both the positive and the negative arrow tests follow
from estimates for products and the comparison of costs.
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

variable {q : ℕ} {Γ : ℕ → Type} [∀ i, Group (Γ i)]
    (I : Ultrafilter ℕ) (u : ℕ → ℕ) (A : ∀ i, Action (Γ i) (Space q))
    (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))

structure Pair (s h : ℕ → ℕ) (t : ℕ) (Δ T : Subgroups q) (g : ∀ i, Γ i) where
  left : Cost q
  right : Cost q
  source : Source I F J s h t Δ left
  target : Target I s h Δ right
  restrict : ∀ X Y, (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ X i ≤ Y i) →
    Controlled I (left X) (left Y)
  transport : Controlled I (right (fun i => moved (A i) (g i) (T i))) (left T)

def Comparison : Prop :=
  ∀ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u →
    ∃ t M : ℕ, ∀ (s h : ℕ → ℕ) (N : ℕ), Tendsto s (I : Filter ℕ) atTop →
      (∀ᶠ i in (I : Filter ℕ), u i ≤ (parameter q (s i))^N ∧ (M+1)*s i ≤ h i ∧ h i ≤ N*s i) →
      Subpower I (fun i => (F i).weight) (fun i => parameter q (s i)) →
      ∀ (Δ T : Subgroups q) (g : ∀ i, Γ i),
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ Δ i ∧
          Δ i ≤ thick ((F i).space (J i)) (h i) ∧ (A i).Stable (Δ i)) →
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ T i ∧
          (orbit (A i) (T i)).Finite ∧ (orbit (A i) (T i)).ncard ≤ 2^(q^2*s i)) →
        Nonempty (Pair I A F J s h t Δ T g)

variable {I u A F J} {s h : ℕ → ℕ} {t M : ℕ} {Δ T : Subgroups q} {g : ∀ i, Γ i}

def Pair.readings (P : Pair I A F J s h t Δ T g) (hs : Tendsto s (I : Filter ℕ) atTop)
    (hh : ∀ᶠ i in (I : Filter ℕ), s i ≤ h i) : ReadingLaws I A F J s h t Δ T g where
  left X := Vanishes I (P.left X)
  right X := Vanishes I (P.right X)
  restrict X Y he := (P.restrict X Y he).vanishes
  reading := P.source.reading hs
  transport := P.transport.vanishes
  cold := P.target.cold hs hh

theorem not_pair_of_obstruction (W : Obstruction I u A F J t M) :
    ¬ Nonempty (Pair I A F J W.s W.h t W.Δ W.T W.g) := by
  rintro ⟨P⟩
  have hh : ∀ᶠ i in (I : Filter ℕ), W.s i ≤ W.h i :=
    W.width.mono fun i hi => (Nat.le_mul_of_pos_left (W.s i) (Nat.succ_pos M)).trans hi.2.1
  exact W.incompatible (P.readings W.grows hh).markers

theorem Comparison.readings (hc : Comparison I u A) : ReadingComparison I u A := by
  intro F J hF
  obtain ⟨t,M,ht⟩ := hc F J hF
  refine ⟨t,M,fun s h N hs hh hw Δ T g hd he => ?_⟩
  obtain ⟨P⟩ := ht s h N hs hh hw Δ T g hd he
  exact ⟨P.readings hs (hh.mono fun i hi => (Nat.le_mul_of_pos_left (s i) (Nat.succ_pos M)).trans hi.2.1)⟩

theorem Comparison.markers (hc : Comparison I u A) : MarkerComparison I u A := hc.readings.markers

theorem raised_detection
    (hc : ∀ w, Tendsto w (I : Filter ℕ) atTop → Subpower I u w → Comparison I w A) :
    DetectionAtRaisedScales I u A :=
  raised_detection_of_readings fun w hw hs => (hc w hw hs).readings

end Packet

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
