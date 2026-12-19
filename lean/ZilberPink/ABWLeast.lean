import ZilberPink.HeightPartial
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# A least-height choice on an ultrafilter

Either every admissible choice exceeds a fixed positive
power of the scale, or one sequence of choices has
subpower height.
-/

namespace ZilberPink.DyadicOrbit.ShortRows

open Filter

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem subpower_of_le {f g : ℕ → ℕ} (h : Subpower I g u) (hle : ∀ᶠ i in (I : Filter ℕ), f i ≤ g i) :
    Subpower I f u := by
  intro n
  filter_upwards [h n,hle] with i hi he
  exact (Nat.pow_le_pow_left he n).trans hi

theorem large_or_small {X : Type} [Inhabited X] (a : X → ℕ) (P : ℕ → X → Prop)
    (hu : Tendsto u (I : Filter ℕ) atTop) :
    (∃ b : ℕ, 0 < b ∧ ∀ᶠ i in (I : Filter ℕ), ∀ x, P i x → u i < (a x)^b) ∨
    (∃ f : ℕ → X, Subpower I (fun i => a (f i)) u ∧ ∀ᶠ i in (I : Filter ℕ), P i (f i)) := by
  classical
  by_cases h : ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in (I : Filter ℕ), ∀ x, P i x → u i < (a x)^b
  · exact Or.inl h
  right
  have hh (b : ℕ) (hb : 0 < b) : ∀ᶠ i in (I : Filter ℕ), ∃ x, P i x ∧ (a x)^b ≤ u i := by
    have hn : ¬ ∀ᶠ i in (I : Filter ℕ), ∀ x, P i x → u i < (a x)^b := fun he => h ⟨b,hb,he⟩
    have he := Ultrafilter.eventually_not.mpr hn
    push Not at he
    exact he
  have hw (i : ℕ) : ∃ x : X, ∀ y, P i y → P i x ∧ a x ≤ a y := by
    by_cases he : ∃ n, ∃ y, P i y ∧ a y = n
    · obtain ⟨x,hx,hc⟩ := Nat.find_spec he
      exact ⟨x,fun y hy => ⟨hx,hc.le.trans (Nat.find_min' he ⟨y,hy,rfl⟩)⟩⟩
    exact ⟨default,fun y hy => (he ⟨_,y,hy,rfl⟩).elim⟩
  choose f hf using hw
  refine ⟨f,?_,(hh 1 zero_lt_one).mono fun i ⟨x,hx,_⟩ => (hf i x hx).1⟩
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [pow_zero] using hu.eventually (eventually_ge_atTop 1)
  filter_upwards [hh n hn] with i hi
  obtain ⟨x,hx,he⟩ := hi
  exact (Nat.pow_le_pow_left (hf i x hx).2 n).trans he

end ZilberPink.DyadicOrbit.ShortRows
