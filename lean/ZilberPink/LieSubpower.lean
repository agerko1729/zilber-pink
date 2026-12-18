import ZilberPink.BoundedLieBasis
import ZilberPink.HeightPartial
import ZilberPink.LieHodgeHeight
import ZilberPink.PointBasisHeight

/-!
# Subpower Hodge basis heights and integral Lie generators

For fixed rank and Hodge indices, the distinguished tensor formats
control every other fixed format through the point Lie algebra.
The bounds are in the given matrix coordinates.
-/

namespace ZilberPink

open Filter

variable {l : Filter ℕ} {b u : ℕ → ℕ}

theorem Subpower.exists_polynomial_bound (hb : Subpower l b u) (hu : Tendsto u l atTop)
    (C : ℝ) (N : ℕ) :
    ∃ H : ℕ → ℕ, Subpower l H u ∧ ∀ i, C * (1 + (b i : ℝ)) ^ N ≤ (H i : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge C
  refine ⟨fun i => K * (1 + b i) ^ N,
    (subpower_const hu K).mul ((Subpower.add hu (subpower_const hu 1) hb).pow N), ?_⟩
  intro i
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right hK (by positivity)

theorem Subpower.of_polynomial_le (hb : Subpower l b u) (hu : Tendsto u l atTop)
    {c : ℕ → ℕ} {C : ℝ} {N : ℕ}
    (h : ∀ᶠ i in l, (c i : ℝ) ≤ C * (1 + (b i : ℝ)) ^ N) :
    Subpower l c u := by
  obtain ⟨H, hH, hh⟩ := hb.exists_polynomial_bound hu C N
  intro k
  filter_upwards [h, hH k] with i hi hHi
  exact (Nat.pow_le_pow_left (Nat.cast_le.mp (hi.trans (hh i))) k).trans hHi

namespace Coordinates.Tensor

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}

/-- The integral matrices span over the complex numbers. The family may be redundant. -/
def PointLieSpanBound {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (hB : Polarized w a Q B) (H : ℕ) : Prop :=
  ∃ (I : Type) (T : I → Matrix (Fin r) (Fin r) ℤ),
    Submodule.span ℂ (Set.range (fun j => (T j).map (Int.castRingHom ℂ))) =
      lieSpace (rational_pointGroup w a B hB.basis) ∧
    ∀ j s t, ‖(T j s t : ℂ)‖ ≤ H

variable {Q : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}

/-- Small distinguished heights give an independent family of at most
`r * r` integral matrices at every index. -/
theorem subpower_integral_lie_basis (hB : ∀ i, Polarized w a (Q i) (B i))
    (hu : Tendsto u l atTop) (hb : Subpower l (fun i => pointBasisHeight w a (B i)) u) :
    ∃ H : ℕ → ℕ, Subpower l H u ∧ ∀ i, ∃ d ≤ r * r, ∃ T : Fin d → Matrix (Fin r) (Fin r) ℤ,
      LinearIndependent ℂ (fun j => (T j).map (Int.castRingHom ℂ)) ∧
      Submodule.span ℂ (Set.range (fun j => (T j).map (Int.castRingHom ℂ))) =
        lieSpace (rational_pointGroup w a (B i) (hB i).basis) ∧
      ∀ j s t, ‖(T j s t : ℂ)‖ ≤ H i := by
  let p := basisFormats r (MatrixWords.characterDegree w a)
  obtain ⟨C, N, _, h⟩ := uniform_integral_lie_basis r p.1 (3 * p.2)
  obtain ⟨H, hH, hh⟩ := hb.exists_polynomial_bound hu C N
  refine ⟨H, hH, fun i => ?_⟩
  obtain ⟨D, hm, hk, hv⟩ := detector_of_pointBasisHeight (hB i)
  obtain ⟨d, hd, T, hi, hs, ht⟩ := h (rational_pointGroup w a (B i) (hB i).basis)
    D hm.le hk (pointBasisHeight w a (B i)) (Nat.cast_nonneg _) hv
  exact ⟨d, hd, T, hi, hs, fun j s t => (ht j s t).trans (hh i)⟩

/-- Even eventual bounds on redundant generators suffice for each fixed format. -/
theorem subpower_basisHeight_of_lie_span (hB : ∀ i, Polarized w a (Q i) (B i))
    (hu : Tendsto u l atTop) {H : ℕ → ℕ} (hH : Subpower l H u)
    (ht : ∀ᶠ i in l, PointLieSpanBound (hB i) (H i)) (m k : ℕ) :
    Subpower l (fun i => basisHeight w a (B i) m k) u := by
  obtain ⟨C, N, _, h⟩ := uniform_basisHeight_of_lie_span r m k
  apply hH.of_polynomial_le hu (C := C) (N := N)
  filter_upwards [ht] with i hi
  obtain ⟨I, T, hs, hh⟩ := hi
  exact h (hB i) T hs (H i) (Nat.cast_nonneg _) hh

theorem subpower_pointBasisHeight_iff_lie_span (hB : ∀ i, Polarized w a (Q i) (B i))
    (hu : Tendsto u l atTop) :
    Subpower l (fun i => pointBasisHeight w a (B i)) u ↔
      ∃ H : ℕ → ℕ, Subpower l H u ∧ ∀ i, PointLieSpanBound (hB i) (H i) := by
  constructor
  · intro hb
    obtain ⟨H, hH, ht⟩ := subpower_integral_lie_basis hB hu hb
    refine ⟨H, hH, fun i => ?_⟩
    obtain ⟨d, _, T, _, hs, hh⟩ := ht i
    exact ⟨Fin d, T, hs, hh⟩
  · rintro ⟨H, hH, ht⟩
    let p := basisFormats r (MatrixWords.characterDegree w a)
    exact subpower_basisHeight_of_lie_span hB hu hH (Eventually.of_forall ht) p.1 p.2

theorem subpower_pointBasisHeight_iff_forall (hB : ∀ i, Polarized w a (Q i) (B i))
    (hu : Tendsto u l atTop) :
    Subpower l (fun i => pointBasisHeight w a (B i)) u ↔
      ∀ m k, Subpower l (fun i => basisHeight w a (B i) m k) u := by
  constructor
  · intro hb
    obtain ⟨H, hH, ht⟩ := (subpower_pointBasisHeight_iff_lie_span hB hu).mp hb
    exact subpower_basisHeight_of_lie_span hB hu hH (Eventually.of_forall ht)
  · intro h
    let p := basisFormats r (MatrixWords.characterDegree w a)
    exact h p.1 p.2

end Coordinates.Tensor

end ZilberPink
