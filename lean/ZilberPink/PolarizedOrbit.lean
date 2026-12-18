import ZilberPink.PositiveSimilitude

/-!
# Polarization along the real orbit

A real change of frame scaling the pairing by a positive real
number preserves the polarized Hodge relations for the same pairing.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {T B : Mat r}

theorem Polarized.of_positive_similitude (hB : Polarized w a Q B)
    (hd : T.det ≠ 0) (hr : T.map (starRingEnd ℂ) = T)
    (hm : ∃ c : ℝ, 0 < c ∧ ∀ v u, pairing Q (T.mulVec v) (T.mulVec u) = (c : ℂ) * pairing Q v u) :
    Polarized w a Q (T * B) := by
  obtain ⟨c, hc, hpair⟩ := hm
  have hstar (v : Vec r) : star (T.mulVec v) = T.mulVec (star v) := by
    have he : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun i => (starRingEnd ℂ).map_mulVec T v i
    rwa [hr] at he
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hd hB.basis,
    hB.nondegenerate, hB.parity, ?_, ?_, ?_⟩
  · rintro p _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, he⟩ := hB.realForm p _ ⟨v, hv, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstar, he]
  · rintro p q _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩ hpq
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hpair,
      hB.orthogonal p q _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩ hpq, mul_zero]
  · rintro p _ ⟨v, hv, rfl⟩ hn
    have hne : B.mulVec v ≠ 0 := by
      intro h
      exact hn (by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])
    have hp := hB.positive p _ ⟨v, hv, rfl⟩ hne
    rw [← Matrix.mulVec_mulVec, hstar, hpair, mul_left_comm, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hp

/-- Every translate of the splitting by the identity path component
of the real point group is polarized by the original pairing. -/
theorem Polarized.of_realIdentityGroup (hB : Polarized w a Q B)
    (hT : T ∈ realIdentityGroup (pointGroup w a B)) : Polarized w a Q (T * B) :=
  hB.of_positive_similitude
    ((pointGroup_le_similitudeGroup hB (realIdentityGroup_subset hT)).1)
    (JoinedIn.target_mem hT).2 (realIdentityGroup_pointGroup_pairing hB hT)

end ZilberPink.Coordinates
