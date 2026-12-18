import ZilberPink.SampleCorrection

/-!
# Vanishing for varying finite lists (§8.2)

The gap transfers zeros of a low polynomial from the samples to the
nearby centers. A choice of one possible counterexample per index then
gives a simultaneous assertion over the list, even when its length
grows. Finiteness at each index suffices for a common neighborhood.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial

variable {I : Type} {l : Filter ℕ} {u k : ℕ → ℕ} {g : ℝ}
    {x z : ℕ → I → ℂ} {E : ℕ → Finset (MvPolynomial I ℂ)}

/-- Selections may take the value zero even at indices with an empty list. -/
def LowHeightList (l : Filter ℕ) (u : ℕ → ℕ) (E : ℕ → Finset (MvPolynomial I ℂ)) : Prop :=
  ∀ f : ℕ → MvPolynomial I ℂ, (∀ n, f n ∈ E n ∨ f n = 0) → LowHeight l u f

theorem tests_mono (I : Type) : Monotone (tests I) := by
  rintro b c h f ⟨K, hK, hF, σ, q, hd, hD, hh, he⟩
  letI := hK
  letI := hF
  refine ⟨K, hK, hF, σ, q, hd.trans h, hD.trans h, fun e => (hh e).trans ?_, he⟩
  gcongr

theorem zero_mem_tests (I : Type) {b : ℕ} (hb : 1 ≤ b) : (0 : MvPolynomial I ℂ) ∈ tests I b := by
  refine ⟨ℚ, inferInstance, inferInstance, algebraMap ℚ ℂ, 0, ?_, ?_, ?_, ?_⟩
  · simpa using hb
  · simp
  · intro e
    simp only [coeff_zero, Height.logHeight₁_zero]
    positivity
  · simp

/-- Subpower bounds on the affine heights and degrees suffice uniformly. -/
theorem lowHeightList_of_tests (hu : Tendsto u l atTop) (hk : Subpower l k u)
    (h : ∀ᶠ n in l, ∀ e ∈ E n, e ∈ tests I (k n)) : LowHeightList l u E := by
  intro f hf
  let b := fun n => max 1 (k n)
  have hb : Subpower l b u := (subpower_const hu 1).max hk
  refine ⟨b, b, b, hb, hb, hb, ?_⟩
  filter_upwards [h] with n hn
  change f n ∈ tests I (b n)
  rcases hf n with he | he
  · exact tests_mono I (le_max_right _ _) (hn _ he)
  · rw [he]
    exact zero_mem_tests I (le_max_left _ _)

/-- Choosing a violating entry wherever one exists makes eventual assertions
for arbitrary selections uniform across the entire varying list. -/
theorem LowHeightList.eventually_all (hE : LowHeightList l u E)
    {P : ℕ → MvPolynomial I ℂ → Prop}
    (h : ∀ f, LowHeight l u f → (∀ n, f n ∈ E n ∨ f n = 0) → ∀ᶠ n in l, P n (f n)) :
    ∀ᶠ n in l, ∀ e ∈ E n, P n e := by
  classical
  have hc (n) : ∃ e, (e ∈ E n ∨ e = 0) ∧ (P n e → ∀ a ∈ E n, P n a) := by
    by_cases hn : ∀ a ∈ E n, P n a
    · exact ⟨0, Or.inr rfl, fun _ => hn⟩
    push Not at hn
    obtain ⟨e, he, he'⟩ := hn
    exact ⟨e, Or.inl he, fun hp => (he' hp).elim⟩
  choose f hf hP using hc
  exact (h f (hE f hf) hf).mono fun n hn => hP n hn

variable [Fintype I]

theorem Gap.eventually_zero_of_near (hz : Gap l u g z) (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hx : ∀ i, Moderate l u g (fun n => x n i))
    (hd : ∀ i, Negligible l u g (fun n => x n i - z n i))
    {f : ℕ → MvPolynomial I ℂ} (hf : LowHeight l u f)
    (he : ∀ᶠ n in l, eval (x n) (f n) = 0) : ∀ᶠ n in l, eval (z n) (f n) = 0 := by
  apply hz f hf
  exact (hf.eval hu hx hd).2.neg.congr (he.mono fun n hn => by simp only [hn, zero_sub, neg_neg])

theorem LowHeightList.eventually_vanish (hE : LowHeightList l u E)
    (hu : 0 ≤ g ∧ Tendsto u l atTop) (hx : ∀ i, Moderate l u g (fun n => x n i))
    (hd : ∀ i, Negligible l u g (fun n => x n i - z n i)) (hz : Gap l u g z)
    (he : ∀ᶠ n in l, ∀ e ∈ E n, eval (x n) e = 0) :
    ∀ᶠ n in l, ∀ e ∈ E n, eval (z n) e = 0 := by
  apply hE.eventually_all
  intro f hf hs
  apply hz.eventually_zero_of_near hu hx hd hf
  filter_upwards [he] with n hn
  rcases hs n with h | h
  · exact hn _ h
  · simp [h]

/-- The chart domain and the neighborhood filter may vary with the index.
For a chart of dimension `t n`, take `F n` to be the neighborhoods of
zero in complex coordinate space of that dimension. -/
theorem LowHeightList.eventually_vanish_germ (hE : LowHeightList l u E)
    {A : ℕ → Type*} {F : ∀ n, Filter (A n)} {c : ∀ n, A n → I → ℂ}
    (hu : 0 ≤ g ∧ Tendsto u l atTop) (hx : ∀ i, Moderate l u g (fun n => x n i))
    (hd : ∀ i, Negligible l u g (fun n => x n i - z n i)) (hz : Gap l u g z)
    (he : ∀ᶠ n in l, ∀ e ∈ E n, eval (x n) e = 0)
    (hc : ∀ f, LowHeight l u f → (∀ᶠ n in l, eval (z n) (f n) = 0) →
      ∀ᶠ n in l, ∀ᶠ v in F n, eval (c n v) (f n) = 0) :
    ∀ᶠ n in l, ∀ᶠ v in F n, ∀ e ∈ E n, eval (c n v) e = 0 := by
  have hz' := hE.eventually_vanish hu hx hd hz he
  have ha : ∀ᶠ n in l, ∀ e ∈ E n, ∀ᶠ v in F n, eval (c n v) e = 0 := by
    apply hE.eventually_all
    intro f hf hs
    apply hc f hf
    filter_upwards [hz'] with n hn
    rcases hs n with h | h
    · exact hn _ h
    · simp [h]
  exact ha.mono fun n hn => (eventually_all_finset (E n)).mpr hn

end ZilberPink.Precision
