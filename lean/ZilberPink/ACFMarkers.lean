import ZilberPink.ACFCount
import ZilberPink.ACFCharacters

/-!
# Marker and transport hypotheses for detection

Each predicate reads an arrow test for a sequence of
subgroups of the band. The two predicates can come
from different measurements. Transport compares only
the marked subgroup with its prescribed translate.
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

abbrev Subgroups (q : ℕ) := ℕ → Submodule R (Space q)

def parameter (q s : ℕ) : ℕ := 2^((2*q^2+1)*s)

theorem count_lt_parameter {s : ℕ} (hs : 0 < s) : (2^(q^2*s))^2 < parameter q s := by
  unfold parameter
  rw [← pow_mul,show q^2*s*2 = 2*q^2*s by ring,add_mul,one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

structure MarkerLaws (s h : ℕ → ℕ) (t : ℕ) (Δ T : Subgroups q) (g : ∀ i, Γ i) where
  left : Subgroups q → Prop
  right : Subgroups q → Prop
  restrict : ∀ X Y, (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ X i ≤ Y i) → left Y → left X
  hot : (∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (h i) →
    (parameter q (s i))^t < maxHeight f) → left (fun i => thick ((F i).space (J i)) (h i))
  transport : left T → right (fun i => moved (A i) (g i) (T i))
  cold : ∀ (f : ℕ → ZVec q) (X : Subgroups q), Subpower I (fun i => height (f i)) (fun i => parameter q (s i)) →
    (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ X i ∧ (Δ i).map (test (f i)) ≤ multiples R (h i) ∧
      (X i).map (test (f i)) = multiples R (h i - s i)) → ¬ right X

def MarkerComparison : Prop :=
  ∀ (F : ℕ → Frame q) (J : ℕ → Finset (Fin q)), Subpower I (fun i => (F i).weight) u →
    ∃ t M : ℕ, ∀ (s h : ℕ → ℕ) (N : ℕ), Tendsto s (I : Filter ℕ) atTop →
      (∀ᶠ i in (I : Filter ℕ), u i ≤ (parameter q (s i))^N ∧ (M+1)*s i ≤ h i ∧ h i ≤ N*s i) →
      Subpower I (fun i => (F i).weight) (fun i => parameter q (s i)) →
      ∀ (Δ T : Subgroups q) (g : ∀ i, Γ i),
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ Δ i ∧
          Δ i ≤ thick ((F i).space (J i)) (h i) ∧ (A i).Stable (Δ i)) →
        (∀ᶠ i in (I : Filter ℕ), multiples (Space q) (h i) ≤ T i ∧
          (orbit (A i) (T i)).Finite ∧ (orbit (A i) (T i)).ncard ≤ 2^(q^2*s i)) →
        Nonempty (MarkerLaws I A F J s h t Δ T g)

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
