import ZilberPink.RealParabolic
import ZilberPink.Similitude

/-!
# Positive similitudes on the real identity path component

For a nonzero form, one entry determines the multiplier.
Along a path of real similitudes from the identity the multiplier
is real, continuous and nonzero, so it stays positive.
-/

namespace ZilberPink.Coordinates

open unitInterval

variable {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {T : Mat r}

theorem realIdentityGroup_similitude {G : Set (Mat r)} (hG : G ⊆ similitudeGroup Q)
    (hT : T ∈ realIdentityGroup G) :
    ∃ c : ℝ, 0 < c ∧ T.transpose * Q.map (algebraMap ℚ ℂ) * T = (c : ℂ) • Q.map (algebraMap ℚ ℂ) := by
  let N := Q.map (algebraMap ℚ ℂ)
  change ∃ c : ℝ, 0 < c ∧ T.transpose * N * T = (c : ℂ) • N
  by_cases hN : N = 0
  · exact ⟨1, zero_lt_one, by simp [hN]⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext h)
  obtain ⟨γ, hγ⟩ := hT
  let A := fun t : I => (γ t).transpose * N * γ t
  let c := fun t : I => (A t i j / N i j).re
  have hc : Continuous c := by
    unfold c A
    fun_prop
  have hn : N.map (starRingEnd ℂ) = N := by ext k l; simp [N]
  have hreal (t : I) : (c t : ℂ) = A t i j / N i j := by
    have ha : (A t).map (starRingEnd ℂ) = A t := by
      unfold A
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, (hγ t).2, hn]
    apply Complex.conj_eq_iff_re.mp
    rw [map_div₀]
    change (A t).map (starRingEnd ℂ) i j / N.map (starRingEnd ℂ) i j = _
    rw [ha, hn]
  have hm (t : I) : c t ≠ 0 ∧ A t = (c t : ℂ) • N := by
    obtain ⟨_, z, hz, he⟩ := hG (hγ t).1
    change A t = z • N at he
    have hcz : (c t : ℂ) = z := by
      rw [hreal, he, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hij]
    exact ⟨fun heq => hz (by rw [← hcz, heq, Complex.ofReal_zero]), by rwa [hcz]⟩
  have h₀ : c 0 = 1 := by simp [c, A, hij]
  have h₁ : 0 < c 1 := by
    by_contra! h
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hc ⟨h, h₀.symm ▸ zero_le_one⟩
    exact (hm t).1 ht
  exact ⟨c 1, h₁, by simpa only [A, Path.target] using (hm 1).2⟩

/-- Real point-group elements joined to the identity scale the
polarization by a positive real number. -/
theorem realIdentityGroup_pointGroup_pairing {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (hB : Polarized w a Q B) (hT : T ∈ realIdentityGroup (pointGroup w a B)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v u, pairing Q (T.mulVec v) (T.mulVec u) = (c : ℂ) * pairing Q v u := by
  obtain ⟨c, hc, he⟩ := realIdentityGroup_similitude (pointGroup_le_similitudeGroup hB) hT
  refine ⟨c, hc, fun v u => ?_⟩
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

end ZilberPink.Coordinates
