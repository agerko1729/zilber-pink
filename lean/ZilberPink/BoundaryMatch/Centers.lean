import ZilberPink.BoundaryMatch.Conjugate
import ZilberPink.CMExplicitReciprocal
import ZilberPink.Reciprocal.Example

/-!
# An explicit pair of ordinary nonisogenous centers
-/

/-!
## Two ordinary limiting values

Take the rational integer 3456 and a Gaussian rational j-invariant. The
second is related to its complex conjugate by a degree-two correspondence.
-/

namespace ZilberPink.Legendre.CM.Ordinary

open Complex Delta
open private ModularValuation.integral_obstruction from ZilberPink.Reciprocal.Example
noncomputable section

private theorem lift_nonreal {t : ℂ} (ht : t.im ≠ 0) : ∃ z : ℂ, 0 < z.im ∧ h z = t := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (t^2 + 64*t) (by decide : 0 < 2)
  let x := (w-t)/32
  have he : 16*x^2 = t*(1-x) := by unfold x; linear_combination hw/64
  have hn : x ≠ 1 := by intro h; rw [h] at he; norm_num at he
  have hi : x.im ≠ 0 := by
    intro h
    have hr : (1-x.re)*t.im = 0 := by
      have hh := congrArg im he
      simp [pow_two, h] at hh
      rw [hh.resolve_left ht, zero_mul]
    have he' := (mul_eq_zero.mp hr).resolve_right ht
    exact hn (Complex.ext (by simpa using (sub_eq_zero.mp he').symm) (by simpa using h))
  let hx := cut_nonreal hi
  exact ⟨tau x, tau_upper hx.1 hx.2, by rw [h_tau hx, div_eq_iff (sub_ne_zero.mpr hn.symm), he]⟩

private theorem degree_two {t : ℂ} (ht : t.im ≠ 0) (hn : t * star t = 4096) :
    Correspondence 2 ((t+16)^3 / t) (star ((t+16)^3 / t)) := by
  obtain ⟨z, hz, he⟩ := lift_nonreal ht
  have ht' : t ≠ 0 := by intro h; rw [h] at ht; simp at ht
  let w := -1/(2*z)
  have hw : 0 < w.im := neg_inv_pos (double_pos hz)
  have eqn : h z * h w = 4096 := by
    rw [show h w = g (2*z) from h_neg_inv (double_pos hz)]
    unfold Delta.h Delta.g
    rw [show 2*z/2 = z by ring]
    field_simp [disc_ne hz, disc_ne (double_pos hz)]
  have he' : h w = star t := mul_left_cancel₀ ht' (by rw [hn, ←he, eqn])
  have hf : J z + 768 = (t+16)^3 / t := by rw [eq_div_iff ht', ←he, J_mul_h hz]
  have hg : J w + 768 = star ((t+16)^3 / t) := by
    change _ = (starRingEnd ℂ) ((t+16)^3 / t)
    rw [map_div₀, map_pow, map_add, map_ofNat, eq_div_iff (map_ne_zero _ |>.mpr ht')]
    change (J w + 768) * star t = (star t+16)^3
    rw [←he', J_mul_h hw]
  rw [←hg, ←hf]
  exact ⟨z, hz, rfl, !![0, -1; 2, 0], by norm_num [Matrix.det_fin_two], by simp [w, frac, row]⟩

private def gaussian := ((37568:ℂ) + 158464*I)/25

private theorem gaussian_match : Correspondence 2 gaussian (star gaussian) := by
  let t := 64*(3+4*I)/5
  have ht : t.im ≠ 0 := by norm_num [t, div_im, normSq_apply]
  have hu : t * star t = 4096 := by
    apply Complex.ext <;> norm_num [t, div_re, div_im, normSq_apply]
  have he : (t+16)^3 / t = gaussian := by
    rw [div_eq_iff (show t ≠ 0 from fun h => ht (by rw [h]; simp))]
    apply Complex.ext <;> norm_num [gaussian, t, pow_succ, div_re, div_im, normSq_apply]
  rw [← he]
  exact degree_two ht hu

private theorem gaussian_image (σ : ℂ ≃+* ℂ) : σ gaussian = gaussian ∨ σ gaussian = star gaussian := by
  have he : (σ I)^2 = I^2 := by rw [←map_pow, I_sq, map_neg, map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · left; simp only [gaussian, map_div₀, map_add, map_mul, map_ofNat, h]
  right
  change σ gaussian = (starRingEnd ℂ) gaussian
  simp only [gaussian, map_div₀, map_add, map_mul, map_ofNat, h, conj_I]

private theorem integer_ordinary : (3456:ℂ) ∉ Andre.singular := by
  rw [Andre.singular_eq]
  rintro ⟨x, hx, he⟩
  have := (reciprocal_j_zero hx hx (by rw [he]; norm_num)).1
  rw [he] at this
  norm_num at this

private theorem gaussian_ordinary : gaussian ∉ Andre.singular := by
  intro h
  have hi := PoleLimits.singular_integral h
  have he : gaussian + star gaussian - 3005 = 11/25 := by
    apply Complex.ext <;> norm_num [gaussian, div_re, div_im, normSq_apply]
  have hj : IsIntegral ℤ (star gaussian) := hi.map (starRingEnd ℂ).toIntAlgHom
  have hk : IsIntegral ℤ (3005:ℂ) := by simpa using isIntegral_algebraMap (A := ℂ) (x := (3005:ℤ))
  have ht := (hi.add hj).sub hk
  rw [he] at ht
  exact ModularValuation.integral_obstruction (a := 11) (b := 25) (by decide) (by decide) ht (by norm_num)

private theorem gaussian_algebraic : IsAlgebraic ℚ gaussian := by
  have hi : IsIntegral ℚ I := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [I_sq]
    exact isIntegral_one.neg)
  have hn (n : ℕ) : IsIntegral ℚ (n:ℂ) := by
    simpa using isIntegral_algebraMap (A := ℂ) (x := (n:ℚ))
  simpa [gaussian, div_eq_mul_inv] using (((hn 37568).add ((hn 158464).mul hi)).mul (hn 25).inv).isAlgebraic

private theorem integer_conjugate : Correspondence 1 (3456:ℂ) (star (3456:ℂ)) := by
  obtain ⟨t, ht, ht', he⟩ := exists_jInvariant 3456
  have hp := Patch.covers ht ht'
  have he' := (J_patch _ hp).trans he
  have h := scale_origin ((Patch.pick t).positive_value hp) 1
  simpa [he'] using h

private theorem gaussian_conjugate (σ : ℂ ≃+* ℂ) :
    Correspondence 2 (σ gaussian) (star (σ gaussian)) := by
  rcases gaussian_image σ with h|h
  · rw [h]; exact gaussian_match
  rw [h, star_star]
  exact Node.correspondence_symm (by decide) gaussian_match

private theorem nonsquare_two : ¬IsSquare (1*2:ℕ) := by
  rintro ⟨n, hn⟩
  by_cases h : n < 2
  · interval_cases n <;> norm_num at hn
  have h' : 2*2 ≤ n*n := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h)
  omega

/-- The independent alternative holds for two ordinary algebraic
values. The first is an integer, as required if it is also the
partner of the divergent coordinate. -/
theorem independent_centers :
    let a : ℂ := 3456
    let b : ℂ := (37568 + 158464*Complex.I)/25
    IsIntegral ℤ a ∧ IsAlgebraic ℚ b ∧
      a ∉ Andre.singular ∧ b ∉ Andre.singular ∧ ¬IncidenceCount.relatedJ a b ∧
      ∀ σ : ℂ ≃+* ℂ, incompatible (σ a) (σ b) := by
  intro a b
  have ha : IsIntegral ℤ (3456:ℂ) := by
    simpa using isIntegral_algebraMap (A := ℂ) (x := (3456:ℤ))
  have h (σ : ℂ ≃+* ℂ) : incompatible (σ 3456) (σ gaussian) := by
    rw [map_ofNat]
    exact ⟨1, 2, by decide, by decide, integer_conjugate, gaussian_conjugate σ, nonsquare_two⟩
  have hn : ¬IncidenceCount.relatedJ 3456 gaussian :=
    (h (RingEquiv.refl ℂ)).not_related (show IsIntegral ℚ (3456:ℂ) from ha.tower_top).isAlgebraic
      integer_ordinary
  exact ⟨ha, gaussian_algebraic, integer_ordinary, gaussian_ordinary, hn, h⟩

end
end ZilberPink.Legendre.CM.Ordinary
