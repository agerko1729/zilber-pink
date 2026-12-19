import ZilberPink.ABGDigits

/-!
# Finite sets of dyadic functions from their reductions
-/

namespace ZilberPink.Trace.ShortWords

open Function Set Filter

variable {X : Type} (S : Set (X → ℤ_[2]))

noncomputable def reduction (m : ℕ) (f : X → ℤ_[2]) : X → ZMod (2^m) :=
  PadicInt.toZModPow m ∘ f

theorem eventually_injective (h : S.Finite) : ∀ᶠ m in atTop, InjOn (reduction m) S := by
  classical
  have hf (a b : X → ℤ_[2]) : ∀ᶠ m in atTop, reduction m a = reduction m b → a = b := by
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ => hab
    have hn : ∃ n, reduction n a ≠ reduction n b := by
      by_contra! h
      exact hab (funext fun x => PadicInt.ext_of_toZModPow.mp (fun n => congrFun (h n) x))
    obtain ⟨n,hn⟩ := hn
    filter_upwards [eventually_ge_atTop n] with m hm he
    apply False.elim
    refine hn (funext fun x => (DyadicOrbit.digit_eq _ _ _).mpr ?_)
    exact (pow_dvd_pow (2:ℤ_[2]) hm).trans ((DyadicOrbit.digit_eq _ _ _).mp (congrFun he x))
  have hh : ∀ᶠ m in atTop, ∀ a ∈ h.toFinset, ∀ b ∈ h.toFinset,
      reduction m a = reduction m b → a = b :=
    (Finset.eventually_all _).mpr fun a _ => (Finset.eventually_all _).mpr fun b _ => hf a b
  filter_upwards [hh] with _ hm a ha b hb he
  exact hm a (h.mem_toFinset.mpr ha) b (h.mem_toFinset.mpr hb) he

theorem finite_of_frequent_bound {N : ℕ}
    (h : ∃ᶠ m in atTop, (reduction m '' S).Finite ∧ (reduction m '' S).ncard ≤ N) : S.Finite := by
  by_contra hn
  obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq hn (N+1)
  obtain ⟨m,⟨hf,hm⟩,hi⟩ := (h.and_eventually (eventually_injective _ T.finite_toSet)).exists
  have he := (ncard_le_ncard (image_mono hT : reduction m '' (T : Set (X → ℤ_[2])) ⊆ reduction m '' S) hf).trans hm
  rw [hi.ncard_image,ncard_coe_finset,ht] at he
  omega

end ZilberPink.Trace.ShortWords
