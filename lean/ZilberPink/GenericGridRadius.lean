import ZilberPink.GenericGridChoice

/-!
# Passing from dyadic scales to a prescribed radius
-/

namespace ZilberPink.Precision.GenericGrid

open Filter Coordinates MvPolynomial Separation
noncomputable section

variable {n d : ℕ} {l : Filter ℕ} {u b r : ℕ → ℕ} {g : ℝ}

private theorem exists_depth (R : ℝ) : ∃ m : ℕ, 0 < R →
    4 * (2:ℝ)⁻¹ ^ m ≤ R ∧ (2:ℝ)^m ≤ 2 + 8 * R⁻¹ := by
  by_cases h : 0 < R
  swap
  · exact ⟨0,fun hp => (h hp).elim⟩
  have he : 1 ≤ 1 + 4/R := le_add_of_nonneg_right (by positivity)
  obtain ⟨n,hn,hh⟩ := exists_nat_pow_near he (show (1:ℝ)<2 by norm_num)
  refine ⟨n+1,fun _ => ⟨?_,?_⟩⟩
  · rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ h]
    linarith
  rw [div_eq_mul_inv] at hn
  rw [pow_succ]
  linarith

theorem exists_uniform (hu : 0 ≤ g ∧ Tendsto u l atTop)
    {R : ℕ → ℝ} (hR : ∀ᶠ a in l, 0 < R a) (hr : Moderate l u g (fun a => ((R a)⁻¹ : ℂ)))
    {x : ℕ → Vec d} (hx : ∀ i, Moderate l u g (fun a => x a i)) :
    ∃ y : ℕ → Vec d, (∀ᶠ a in l, dist (y a) (x a) < R a) ∧ Uniform l u g y := by
  choose m hm using fun a => exists_depth (R a)
  have hb : Moderate l u g (fun a => (2:ℂ)^m a) := by
    have h : Moderate l u g (fun a => ((2 + 8 * (R a)⁻¹ : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_inv] using
        (moderate_const hu 2).add hu ((moderate_const hu 8).mul hu hr)
    refine h.of_norm_le ?_
    filter_upwards [hR] with a ha
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    simpa using (hm a ha).2
  obtain ⟨y,hy,he⟩ := exists_uniform_dyadic hu hb hx
  exact ⟨y,hR.mono fun a h => (hy a).trans_le (hm a h).1,he⟩

end
end ZilberPink.Precision.GenericGrid
