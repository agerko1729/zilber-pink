import ZilberPink.Chow

/-!
# Incidence descriptions in minimal dimension

One coordinate suffices to describe the empty set and the whole
ambient set. With exactly one projective coordinate these are
the only possibilities because the ambient set has at most one point.
-/

namespace ZilberPink.Chow

open Set MvPolynomial

variable {P : Type} (T : Presentation P)

theorem decode_described {i : ℕ} (hi : i ∈ Set.Icc 1 T.n)
    {f : MvPolynomial (Fin i × Fin T.n) ℂ} (hf : ∀ e, IsAlgebraic ℚ (f.coeff e)) :
    decode T i f ∈ described T := by
  obtain ⟨k, hk⟩ := (HeightBox.exists_forms_iff f).mpr hf
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i, hi, f, hk, rfl⟩⟩

theorem ambient_described (hn : 0 < T.n) : T.ambient ∈ described T := by
  have he : decode T 1 0 = T.ambient := by ext x; simp [decode]
  rw [← he]
  exact decode_described T ⟨le_rfl, hn⟩ (by intro e; rw [coeff_zero]; exact isIntegral_zero.isAlgebraic)

theorem empty_described (hn : 0 < T.n) : ∅ ∈ described T := by
  have he : decode T 1 1 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨_, hx⟩
    have h := hx 0 (by simp)
    simp at h
  rw [← he]
  apply decode_described T ⟨le_rfl, hn⟩
  intro e
  simp only [coeff_one]
  split
  · exact isIntegral_one.isAlgebraic
  · exact isIntegral_zero.isAlgebraic

theorem described_of_one (hn : T.n = 1) {Z : Set P} (hZ : Z ⊆ T.ambient) :
    Z ∈ described T := by
  by_cases h : Z.Nonempty
  · obtain ⟨x, hx⟩ := h
    let i : Fin T.n := ⟨0, by omega⟩
    have hu (j : Fin T.n) : j = i := by apply Fin.ext; have := j.isLt; simp only [i]; omega
    have hv (y : P) (hy : y ∈ T.ambient) : T.rep y i ≠ 0 := by
      intro he
      exact T.valid y hy (funext fun j => by simp [hu j, he])
    have he : Z = T.ambient := by
      apply Set.Subset.antisymm hZ
      intro y hy
      have hxy : x = y := by
        apply T.inj x (hZ hx) y hy (T.rep x i / T.rep y i) (div_ne_zero (hv x (hZ hx)) (hv y hy))
        funext j
        rw [hu j, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hv y hy)]
      exact hxy ▸ hx
    rw [he]
    exact ambient_described T (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact empty_described T (by omega)

end ZilberPink.Chow
