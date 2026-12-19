import ZilberPink.PointBasisHeight
import ZilberPink.UniformFlagHeight

/-!
# Integer flag tests of polynomial size in a marked Hodge basis

The tests vanish on the arithmetic closure of the reference
orbit. On invertible matrices their common zeros give exactly the
two conditions needed to control the derivative of a moving flag.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ}

/-- An exact test for the filtered line and rank conditions. -/
structure FlagSystem (hB : Polarized w a Q B) (n : ℤ) where
  D : LineDetector (pointGroup w a B)
  E : Finset (MvPolynomial (Fin r × Fin r) ℤ)
  test : ∀ A : Mat r, A.det ≠ 0 →
    ((∀ s, weight w a s < 0 → (rho D.m D.k A⁻¹).mulVec D.v s = 0) ∧
      Filtered.rank (parabolicSpace a A) (lieSpace (rational_pointGroup w a B hB.basis)) ≤ n ↔
      ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0)

/-- The test does not have to define the orbit closure. -/
theorem FlagSystem.vanishes {hB : Polarized w a Q B} {n : ℤ} (F : FlagSystem hB n)
    (h : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) ≤ n)
    {A : Mat r} (hA : A ∈ arithmeticFrameClosure (orbitFrames a (pointGroup w a B) B)) :
    ∀ p ∈ F.E, eval₂ (Int.castRingHom ℂ) (fun ij => A ij.1 ij.2) p = 0 := by
  intro p hp
  apply hA.2 p
  intro T ht
  have hG := rational_pointGroup w a B hB.basis
  exact (F.test T ht.1).mp ⟨F.D.filtered_on_orbitFrames hG hB (torus_le_pointGroup w a B) ht,
    (hG.rank_eq_on_orbitFrames hB.basis ht).le.trans h⟩ p hp

/-- The uniform constants depend only on rank and the bound on
the absolute Hodge indices. The coefficient estimate needs the
integer cost in the same marking as the flags. -/
theorem uniform_flagSystem_of_basisHeight (r b : ℕ) :
    let m := (basisFormats r b).1
    let k := (basisFormats r b).2
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
        ∀ {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} (hB : Polarized w a Q B) (n : ℤ),
          ∃ F : FlagSystem hB n,
            F.D.m = m ∧ F.D.k ≤ 3 * k ∧ (∀ s, ‖F.D.v s‖ ≤ basisHeight w a B m k) ∧
            F.E.card ≤ flagEquationCount r m (3 * k) ∧
            (∀ p ∈ F.E, p.totalDegree ≤ flagEquationDegree r m (3 * k)) ∧
            ∀ p ∈ F.E, ∀ e, ‖((p.coeff e : ℤ) : ℂ)‖ ≤ C * (1 + (basisHeight w a B m k : ℝ)) ^ N := by
  intro m k
  have h := (uniform_pointGroup_detector r b).choose_spec.choose_spec
  obtain ⟨C, N, hc, he⟩ := uniform_integral_flag_equations r m (3 * k)
  refine ⟨C, N, hc, fun w a ha {Q B} hB n => ?_⟩
  obtain ⟨L, hl, hj⟩ := h w a ha B hB.basis
  change L.m = m at hl
  change L.k ≤ k at hj
  have ht := (basisHeight_spec w a B m k).2 L.k hj
  obtain ⟨D, hm', hk', hh⟩ := L.exists_small_of_basisBound hB (H := basisHeight w a B m k)
    (by rw [hl]; exact ht)
  have hm := hm'.trans hl
  have hk : D.k ≤ 3 * k := by omega
  obtain ⟨E, hcard, hd, hs, htest⟩ :=
    he (rational_pointGroup w a B hB.basis) D hm.le hk _ (Nat.cast_nonneg _) hh w a n
  exact ⟨⟨D, E, htest⟩, hm, hk, hh, hcard, hd, hs⟩

end ZilberPink.Coordinates.Tensor
