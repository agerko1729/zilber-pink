import ZilberPink.ABWLeast

/-!
# Polynomial bounds by raising the scale

If the least feasible cost grows faster than every
polynomial, it can itself serve as a scale at which
the inputs are subpower. The argument also covers
the possible nonexistence of feasible data.
-/

namespace ZilberPink.DyadicOrbit.ShortRows

open Filter

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem polynomial_of_rescaling (hu : Tendsto u (I : Filter ℕ) atTop) (P : ℕ → ℕ → Prop)
    (h : ∀ w : ℕ → ℕ, Tendsto w (I : Filter ℕ) atTop → Subpower I u w →
      ∃ a : ℕ → ℕ, Subpower I a w ∧ ∀ᶠ i in (I : Filter ℕ), P i (a i)) :
    ∃ n : ℕ, ∀ᶠ i in (I : Filter ℕ), ∃ a ≤ (u i)^n, P i a := by
  classical
  by_contra hb
  let w (i : ℕ) := if hi : ∃ a, P i a then Nat.find hi else (u i)^(u i)
  have hw : Subpower I u w := by
    intro n
    have hn : ∀ᶠ i in (I : Filter ℕ), ∀ a ≤ (u i)^n, ¬ P i a := by
      have he : ¬ ∀ᶠ i in (I : Filter ℕ), ∃ a ≤ (u i)^n, P i a := fun hc => hb ⟨n,hc⟩
      have hh := Ultrafilter.eventually_not.mpr he
      push Not at hh
      exact hh
    filter_upwards [hu.eventually (eventually_ge_atTop (n+1)),hn] with i hi hc
    unfold w
    split
    · rename_i hp
      exact (lt_of_not_ge (fun he => hc _ he (Nat.find_spec hp))).le
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have ht : Tendsto w (I : Filter ℕ) atTop := by
    apply tendsto_atTop_mono' _ _ hu
    simpa using hw 1
  obtain ⟨a,ha,hp⟩ := h w ht hw
  obtain ⟨i,hi,hci,hai⟩ := ((ht.eventually (eventually_ge_atTop 2)).and (hp.and (ha 2))).exists
  have hle : w i ≤ a i := by
    unfold w
    rw [dif_pos (show ∃ k, P i k from ⟨a i,hci⟩)]
    exact Nat.find_min' _ hci
  rw [pow_two] at hai
  have hh := (Nat.mul_le_mul (hi.trans hle) hle).trans hai
  omega

end ZilberPink.DyadicOrbit.ShortRows
