import ZilberPink.PolarizationSum

/-!
# The sign of the polarization on adjacent Hodge layers
-/

namespace ZilberPink.Coordinates.FiniteMonodromy

open Matrix

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B C : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {u v : Vec r}

noncomputable def energy (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (v : Vec r) : ℝ :=
  (Complex.I ^ (2 * p - w) * pairing Q v (star v)).re

theorem continuous_energy : Continuous (energy w p Q) := by
  unfold energy pairing
  fun_prop

@[simp] theorem energy_zero : energy w p Q 0 = 0 := by simp [energy, pairing]

theorem energy_smul (z : ℂ) (v : Vec r) : energy w p Q (z • v) = ‖z‖ ^ 2 * energy w p Q v := by
  unfold energy
  rw [star_smul, pairing_eq_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← pairing_eq_dotProduct, ← mul_assoc z, Complex.star_def,
    Complex.mul_conj, ← Complex.sq_norm, mul_left_comm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_pred (hB : Polarized w a Q B) (hv : v ∈ piece a B (p - 1)) (hn : v ≠ 0) :
    energy w p Q v < 0 := by
  have hp := hB.positive _ _ hv hn
  unfold energy
  rw [show 2 * p - w = 2 + (2 * (p - 1) - w) by omega, zpow_add₀ Complex.I_ne_zero,
    zpow_two, Complex.I_mul_I, neg_one_mul, neg_mul, Complex.neg_re]
  exact neg_neg_of_pos hp

theorem mem_columns (hd : B.det ≠ 0) (S : Set (Fin r)) (v : Vec r) :
    v ∈ columnSpace B S ↔ ∀ i ∉ S, B⁻¹.mulVec v i = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hd
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [mulVec_mulVec, B.nonsing_inv_mul hu, one_mulVec]
  exact fun h => ⟨_, h, by rw [mulVec_mulVec, B.mul_nonsing_inv hu, one_mulVec]⟩

theorem columns_smul {S : Set (Fin r)} (hv : v ∈ columnSpace B S) (z : ℂ) :
    z • v ∈ columnSpace B S := by
  obtain ⟨t, ht, rfl⟩ := hv
  exact ⟨z • t, fun i hi => by simp only [Pi.smul_apply, ht i hi, smul_zero], mulVec_smul ..⟩

theorem orthogonal_of_absent (hB : Polarized w a Q B) (hv : v ∈ piece a B p)
    (hu : ∀ j, a j = p → B⁻¹.mulVec u j = 0) :
    pairing Q u (star v) = 0 ∧ pairing Q v (star u) = 0 := by
  have h (q : ℤ) : pairing Q (hodgeComponent a B u q) (star v) = 0 ∧
      pairing Q v (star (hodgeComponent a B u q)) = 0 := by
    by_cases he : q = p
    · subst q
      have hz : hodgeComponent a B u p = 0 := by
        unfold hodgeComponent
        rw [show (fun j => if a j = p then B⁻¹.mulVec u j else 0) = 0 by
          funext j
          split_ifs with h
          · exact hu j h
          · rfl, mulVec_zero]
      simp [hz, pairing]
    have he := hodgeComponent_mem a B u q
    exact ⟨hB.orthogonal _ _ _ _ he (hB.realForm _ _ hv) (by omega),
      hB.orthogonal _ _ _ _ hv (hB.realForm _ _ he) (by omega)⟩
  rw [← sum_hodgeComponent a hB.basis u, pairing_eq_dotProduct, pairing_eq_dotProduct,
    sum_dotProduct, star_sum, mulVec_sum, dotProduct_sum]
  simp only [← pairing_eq_dotProduct]
  exact ⟨Finset.sum_eq_zero fun q _ => (h q).1, Finset.sum_eq_zero fun q _ => (h q).2⟩

theorem energy_add (hB : Polarized w a Q B) (hv : v ∈ piece a B p)
    (hu : ∀ j, a j = p → B⁻¹.mulVec u j = 0) :
    energy w p Q (v + u) = energy w p Q v + energy w p Q u := by
  obtain ⟨h, k⟩ := orthogonal_of_absent hB hv hu
  simp only [energy, star_add, pairing_eq_dotProduct, mulVec_add, dotProduct_add, add_dotProduct]
  rw [pairing_eq_dotProduct] at h k
  rw [h, k, zero_add, add_zero, mul_add, Complex.add_re]

theorem piece_of_fixed_above (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (hf : ∀ q, p < q → piece a C q ⊆ piece a B q)
    (hs : u ∈ step a C p) (hl : ∀ i, p < a i → B⁻¹.mulVec u i = 0) :
    u ∈ piece a C p := by
  apply (mem_columns hC.basis _ _).mpr
  intro j hj
  change a j ≠ p at hj
  rcases lt_or_gt_of_ne hj with hj | hj
  · exact (mem_columns hC.basis _ _).mp hs j hj.not_ge
  let v := hodgeComponent a C u (a j)
  have hv : v ∈ piece a C (a j) := hodgeComponent_mem ..
  have he (i : Fin r) (hi : a i = a j) : C⁻¹.mulVec v i = C⁻¹.mulVec u i := by
    rw [show v = C.mulVec _ from rfl, mulVec_mulVec, C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hC.basis),
      one_mulVec, if_pos hi]
  have hz := (orthogonal_of_absent hB (hf _ hj hv) (fun i hi => hl i (hi.symm ▸ hj))).1
  have hk : pairing Q (u - v) (star v) = 0 := by
    apply (orthogonal_of_absent hC hv ?_).1
    intro i hi
    rw [mulVec_sub, Pi.sub_apply, he i hi, sub_self]
  rw [pairing_eq_dotProduct, sub_dotProduct, ← pairing_eq_dotProduct, ← pairing_eq_dotProduct,
    hz, zero_sub, neg_eq_zero] at hk
  have hn : v = 0 := by
    by_contra hn
    have h := hC.positive _ _ hv hn
    rw [hk, mul_zero, Complex.zero_re] at h
    exact lt_irrefl _ h
  rw [← he j rfl, hn, mulVec_zero, Pi.zero_apply]

end ZilberPink.Coordinates.FiniteMonodromy
