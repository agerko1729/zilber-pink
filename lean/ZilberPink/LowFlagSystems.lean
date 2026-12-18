import ZilberPink.IntegralSubstitution
import ZilberPink.SmallFlagSystems

/-!
# Low equations for moving flag frames

Integer equations of fixed degrees and coefficients polynomial in the
marked basis cost have subpower logarithmic height. The same holds
after expressing the frame by fixed integral coordinate polynomials.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial Filter

variable {I : Type} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {hB : Polarized w a Q B} {n : ℤ}

/-- A frame expressed in the affine coordinates of a comparison. -/
noncomputable def frameValue (S : Fin r × Fin r → MvPolynomial I ℤ) (x : I → ℂ) : Mat r :=
  fun i j => eval₂ (Int.castRingHom ℂ) x (S (i, j))

/-- Pull the tests back to the affine coordinates. -/
noncomputable def FlagSystem.pullback (F : FlagSystem hB n)
    (S : Fin r × Fin r → MvPolynomial I ℤ) : Finset (MvPolynomial I ℂ) := by
  classical
  exact F.E.image (fun p => map (Int.castRingHom ℂ) (bind₁ S p))

theorem FlagSystem.eval_pullback (F : FlagSystem hB n)
    (S : Fin r × Fin r → MvPolynomial I ℤ) (x : I → ℂ) :
    (∀ p ∈ F.pullback S, eval x p = 0) ↔
      ∀ p ∈ F.E, eval₂ (Int.castRingHom ℂ) (fun ij => frameValue S x ij.1 ij.2) p = 0 := by
  classical
  have he (p : MvPolynomial (Fin r × Fin r) ℤ) :
      eval x (map (Int.castRingHom ℂ) (bind₁ S p)) =
        eval₂ (Int.castRingHom ℂ) (fun ij => frameValue S x ij.1 ij.2) p := by
    rw [eval_map]
    exact eval₂Hom_bind₁ _ _ _ _
  simp only [pullback, Finset.forall_mem_image, he]

/-- No subpower assumption on the basis height is needed here.
It can be as large as the entire comparison scale. -/
theorem low_flagSystems (w : ℤ) (a : Fin r → ℤ) :
    ∀ {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
      (hB : ∀ i, Polarized w a (Q i) (B i)) (n : ℕ → ℤ) {l : Filter ℕ} {u : ℕ → ℕ},
      Tendsto u l atTop → (∀ᶠ i in l, pointBasisHeight w a (B i) ≤ u i) →
        ∃ F : ∀ i, FlagSystem (hB i) (n i), ∀ (I : Type) (S : Fin r × Fin r → MvPolynomial I ℤ),
          Precision.LowHeightList l u (fun i => (F i).pullback S) := by
  obtain ⟨C, N, hc, h⟩ := uniform_flagSystem_of_basisHeight r (MatrixWords.characterDegree w a)
  intro Q B hB n l u hu hb
  choose F hm hk hv hcard hd he using fun i => h w a le_rfl (hB i) (n i)
  refine ⟨F, fun I S => Precision.lowHeightList_bind₁_of_integral S hu (.of_forall hd)
    (C := C) (N := N) ?_⟩
  filter_upwards [hb] with i hi p hp e
  refine (he i p hp e).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hi) 1) _

theorem exists_low_flagSystems (w : ℤ) (a : Fin r → ℤ) :
    ∃ m k : ℕ, ∀ {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
      (hB : ∀ i, Polarized w a (Q i) (B i)) (n : ℕ → ℤ) {l : Filter ℕ} {u : ℕ → ℕ},
      Tendsto u l atTop → (∀ᶠ i in l, basisHeight w a (B i) m k ≤ u i) →
        ∃ F : ∀ i, FlagSystem (hB i) (n i), ∀ (I : Type) (S : Fin r × Fin r → MvPolynomial I ℤ),
          Precision.LowHeightList l u (fun i => (F i).pullback S) := by
  let t := basisFormats r (MatrixWords.characterDegree w a)
  exact ⟨t.1, t.2, low_flagSystems w a⟩

end ZilberPink.Coordinates.Tensor
