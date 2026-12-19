import ZilberPink.CMIndexDeterminant
import ZilberPink.CMParameterIndex

/-!
# Arithmetic invariance of the determinant test in arbitrary patch markings
-/

namespace ZilberPink.Legendre.CM

noncomputable section

theorem matches_map_iff {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) {x y : ℂ} {i j i' j' : Patch}
    (hx : x ∈ i.region) (hy : y ∈ j.region) (hx' : σ x ∈ i'.region) (hy' : σ y ∈ j'.region) :
    (∃ A : MatZ, A.det=N ∧ Matches (A.map (Int.castRingHom ℂ)) (i'.value (σ x)) (j'.value (σ y))) ↔
      ∃ A : MatZ, A.det=N ∧ Matches (A.map (Int.castRingHom ℂ)) (i.value x) (j.value y) := by
  rw [← correspondence_iff_periods hN hx' hy',← correspondence_iff_periods hN hx hy,
    ← map_jInvariant,← map_jInvariant,correspondence_map_iff hN]

end
end ZilberPink.Legendre.CM
