import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import ZilberPink.EqualOrbit

/-!
# The real dimension of the infinitesimal flag orbit

Complex conjugation exchanges lowering and raising directions.
Adding the conjugate of a lowering direction makes a real matrix
without changing its class modulo the flag stabilizer.
-/

namespace ZilberPink.Coordinates

open Module

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- Real matrices in the Lie algebra defined by holomorphic arcs. -/
def realLieSpace (hG : RationalGroup G) : Submodule ℝ (Mat r) where
  carrier := {A | A ∈ lieSpace hG ∧ A.map (starRingEnd ℂ) = A}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' {A C} hA hC := by
    refine ⟨Submodule.add_mem _ hA.1 hC.1, ?_⟩
    rw [Matrix.map_add _ (map_add _), hA.2, hC.2]
  smul_mem' t A h := by
    refine ⟨((lieSpace hG).restrictScalars ℝ).smul_mem t h.1, ?_⟩
    ext i j
    have he := congrArg (fun A : Mat r => A i j) h.2
    change (starRingEnd ℂ) (A i j) = A i j at he
    simp [he]

private theorem negative_positive (W : Weights a) (hB : B.det ≠ 0) (T : Mat r) :
    negative w B W (positive w B W T) = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hB
  apply sandwich_inj hu
  ext i j
  rw [negative_entry w B W hu, positive_entry w B W hu, map_zero]
  by_cases h : a i < a j
  · simp [h, h.not_gt]
  · simp [h]

/-- The infinitesimal projection of the real Lie space onto the
complex flag orbit is surjective as a real-linear map. -/
theorem exists_realLie_mod_parabolic (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) {T : Mat r} (ht : T ∈ lieSpace hG) :
    ∃ A ∈ realLieSpace hG, T - A ∈ parabolicSpace a B := by
  obtain ⟨W⟩ := exists_weights a
  let N := negative w B W
  let U := N T
  have hU : U ∈ lieSpace hG := negative_mem W hB.basis hG hT ht
  have hR : U + U.map (starRingEnd ℂ) ∈ realLieSpace hG := by
    refine ⟨(lieSpace hG).add_mem hU (hG.conj_mem_lie hU), ?_⟩
    ext i j
    simp [add_comm]
  have hc : U.map (starRingEnd ℂ) = positive w B W (T.map (starRingEnd ℂ)) := by
    rw [positive_eq_conj W hB, show (T.map (starRingEnd ℂ)).map (starRingEnd ℂ) = T by ext; simp]
  refine ⟨_, hR, ?_⟩
  rw [← negative_ker (w := w) W hB.basis, LinearMap.mem_ker, map_sub, map_add, hc,
    negative_positive W hB.basis, add_zero]
  change negative w B W T - negative w B W (negative w B W T) = 0
  rw [negative_idempotent w B W (isUnit_iff_ne_zero.mpr hB.basis), sub_self]

/-- The real dimension of the real Lie space modulo its directions
preserving the flag is twice the complex orbit rank. -/
theorem real_orbit_rank (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) :
    Filtered.rank ((parabolicSpace a B).restrictScalars ℝ) (realLieSpace hG) =
      2 * Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨W⟩ := exists_weights a
  let N := negative w B W
  let L := lieSpace hG
  let R := realLieSpace hG
  have hker : N.ker = parabolicSpace a B := negative_ker W hB.basis
  have hrker : (N.restrictScalars ℝ).ker = (parabolicSpace a B).restrictScalars ℝ := by
    rw [← hker]
    rfl
  have he : R.map (N.restrictScalars ℝ) = (L.map N).restrictScalars ℝ := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hv.1, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, h⟩ := exists_realLie_mod_parabolic hG hB hT hv
      rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
      exact ⟨u, hu, h.symm⟩
  have hi : finrank ℝ ((L.map N).restrictScalars ℝ) = 2 * finrank ℂ (L.map N) :=
    finrank_real_of_complex (L.map N)
  have h1 := Filtered.map_add_kernel (N.restrictScalars ℝ) R
  have h2 := Filtered.map_add_kernel N L
  rw [hrker, he, hi] at h1
  rw [hker] at h2
  change Filtered.rank _ R = 2 * Filtered.rank _ L
  unfold Filtered.rank
  omega

end ZilberPink.Coordinates
