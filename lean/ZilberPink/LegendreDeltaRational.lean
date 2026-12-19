import ZilberPink.LegendreDeltaDenominator

/-!
# Rational Legendre parameters with integral j-invariant

Inside the real interval (0,1), write x=n/16. Integrality
of 16/x and 16/(1-x) forces both n and 16-n to divide 256.
Only n=8 survives. The two other intervals reduce to this
one by permuting the punctures.
-/

namespace ZilberPink.Legendre

open Set
noncomputable section

theorem rat_integer_of_integral {x : ℚ} (hx : IsIntegral ℤ (x:ℂ)) : ∃ n : ℤ, x = n := by
  obtain ⟨n,hn⟩ := hx.exists_int_iff_exists_rat.mp ⟨x,rfl⟩
  exact ⟨n,by exact_mod_cast hn⟩

private theorem middle_of_integral {x : ℚ} (hl : 0 < x) (hu : x < 1)
    (hj : IsIntegral ℤ (jInvariant x)) : x = 1/2 := by
  have h₀ : (x:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h₁ : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
  have ht : IsIntegral ℤ ((16*x:ℚ):ℂ) := by
    push_cast
    exact integral_scaled_of_j h₀ h₁ hj
  have hr : IsIntegral ℤ ((16/x:ℚ):ℂ) := by
    push_cast
    exact integral_reciprocal_of_j h₀ h₁ hj
  have hs : IsIntegral ℤ ((16/(1-x):ℚ):ℂ) := by
    push_cast
    exact integral_complement_of_j h₀ h₁ hj
  obtain ⟨n,hn⟩ := rat_integer_of_integral ht
  obtain ⟨a,ha⟩ := rat_integer_of_integral hr
  obtain ⟨b,hb⟩ := rat_integer_of_integral hs
  have hmin : 0 < n := by exact_mod_cast (show 0 < (n:ℚ) by linarith)
  have hmax : n < 16 := by exact_mod_cast (show (n:ℚ) < 16 by linarith)
  have hd : n ∣ 256 := by
    refine ⟨a,?_⟩
    have he : (256 : ℚ) = n * (a : ℚ) := by rw [← hn,← ha]; field_simp; norm_num
    exact_mod_cast he
  have he : 16-n ∣ 256 := by
    refine ⟨b,?_⟩
    have he : (256 : ℚ) = (16 - n) * (b : ℚ) := by
      rw [← hn,← hb]
      field_simp [sub_ne_zero.mpr hu.ne.symm]
      ring
    exact_mod_cast he
  have ht : n = 8 := by interval_cases n <;> omega
  rw [ht] at hn
  norm_num at hn
  linarith

private theorem right_of_integral {x : ℚ} (h : 1 < x) (hj : IsIntegral ℤ (jInvariant x)) : x = 2 := by
  have hp : 0 < x := zero_lt_one.trans h
  have he : IsIntegral ℤ (jInvariant (↑(x⁻¹) : ℂ)) := by
    rw [Rat.cast_inv,jInvariant_inv (by exact_mod_cast hp.ne') (by exact_mod_cast h.ne')]
    exact hj
  have hh := middle_of_integral (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ h) he
  simpa using congrArg Inv.inv hh

theorem rational_of_integral_j {x : ℚ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hj : IsIntegral ℤ (jInvariant x)) :
    x = -1 ∨ x = 1/2 ∨ x = 2 := by
  rcases lt_or_gt_of_ne h₀ with hl | hl
  · have he : IsIntegral ℤ (jInvariant (↑(1-x) : ℂ)) := by
      rw [Rat.cast_sub,Rat.cast_one,← S,jInvariant_S]
      exact hj
    have ht := right_of_integral (by linarith : 1 < 1-x) he
    left
    linarith
  rcases lt_or_gt_of_ne h₁ with hu | hu
  · exact .inr (.inl (middle_of_integral hl hu hj))
  exact .inr (.inr (right_of_integral hu hj))

theorem neg_one_exceptional : (-1:ℂ) ∈ exceptional := by
  refine ⟨by norm_num,by norm_num,?_⟩
  have h := half_exceptional.2.2
  rw [show Patch.pick (1/2) = .middle by norm_num [Patch.pick]] at h
  rw [show Patch.pick (-1) = .left by norm_num [Patch.pick]]
  change Coordinates.UpperCharts.QuadraticSlope (tau (T (-1)))
  rw [show T (-1) = 1/2 by norm_num [T]]
  exact h

end
end ZilberPink.Legendre
