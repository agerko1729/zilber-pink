import ZilberPink.ACDModel

/-!
# The independence test from a pure negative quotient

At weight minus one the action of a weight-lowering logarithm
on weight zero vanishes modulo weight minus two. In lower
weights only types with first index at least minus one may
occur in the image of an element of the zeroth filtration step.
Conjugate types then give independent equations.
-/

namespace ZilberPink.Coordinates.WeightDescent

variable {I : Type} {j : ℕ} {b v : Space I}

/-- Here `v` represents the action of the real logarithm on
a class in the zeroth filtration step modulo the current
weight kernel. The target has weight `-j-1`. -/
theorem opposed_of_pure (C : ℤ → Space I →ₗ[ℂ] Space I)
    (hb : ∀ p, star (C p b) = C (-(j:ℤ)-1-p) b)
    (hv : ∀ p, star (C p v) = C (-(j:ℤ)-1-p) v)
    (hv₀ : j = 0 → ∀ p, C p v = 0) (hv₁ : ∀ p < -1, C p v = 0)
    (hp : ∀ p < 0, C p (b + Complex.I • v) = 0) :
    (∀ p, C p b = 0) ∧ (∀ p, C p v = 0) := by
  have hn (p : ℤ) (h : p < 0) : C p b = 0 ∧ C p v = 0 := by
    have hh := hp p h
    rw [map_add,map_smul] at hh
    let q := -(j:ℤ)-1-p
    have he : -(j:ℤ)-1-q = p := by unfold q; omega
    have h' : C p v = 0 := by
      by_cases hq : q < 0
      · have hm := congrArg star (hp q hq)
        rw [map_add,map_smul,star_add,star_smul,hb,hv,he,star_zero,Complex.star_def,Complex.conj_I,neg_smul] at hm
        have hz : Complex.I • C p v = -(Complex.I • C p v) := add_left_cancel (hh.trans hm.symm)
        have hz' : (2:ℂ) • (Complex.I • C p v) = 0 := by
          rw [two_smul]
          exact add_eq_zero_iff_eq_neg.mpr hz
        exact (smul_eq_zero.mp ((smul_eq_zero.mp hz').resolve_left (by norm_num))).resolve_left Complex.I_ne_zero
      rcases Nat.eq_zero_or_pos j with h₀ | h₀
      · exact hv₀ h₀ p
      exact hv₁ p (by unfold q at hq; omega)
    exact ⟨by simpa only [h',smul_zero,add_zero] using hh,h'⟩
  have hall (p : ℤ) : C p b = 0 ∧ C p v = 0 := by
    by_cases h : p < 0
    · exact hn p h
    obtain ⟨h₁,h₂⟩ := hn (-(j:ℤ)-1-p) (by omega)
    exact ⟨star_eq_zero.mp ((hb p).trans h₁),star_eq_zero.mp ((hv p).trans h₂)⟩
  exact ⟨fun p => (hall p).1,fun p => (hall p).2⟩

/-- Sufficient linear data for the `Model.opposed` hypothesis on
one graded piece. The projections only have to separate vectors
modulo the next weight kernel. -/
theorem opposed_on_quotient (C : ℤ → Space I →ₗ[ℂ] Space I)
    (J K P : Space I →ₗ[ℂ] Space I)
    (hs : ∀ x, J x = 0 → (∀ p, C p x = 0) → K x = 0)
    (hr : ∀ x, J x = 0 → star x = x → ∀ p, star (C p x) = C (-(j:ℤ)-1-p) x)
    (hf : ∀ x, J x = 0 → P x = 0 → ∀ p < 0, C p x = 0)
    (hb : star b = b) (hb' : J b = 0) (hv : star v = v) (hv' : J v = 0)
    (hv₀ : j = 0 → ∀ p, C p v = 0) (hv₁ : ∀ p < -1, C p v = 0)
    (hp : P (b + Complex.I • v) = 0) : K b = 0 ∧ K v = 0 := by
  obtain ⟨h₁,h₂⟩ := opposed_of_pure C (hr b hb' hb) (hr v hv' hv) hv₀ hv₁
    (hf _ (by rw [map_add,map_smul,hb',hv',smul_zero,add_zero]) hp)
  exact ⟨hs _ hb' h₁,hs _ hv' h₂⟩

end ZilberPink.Coordinates.WeightDescent
