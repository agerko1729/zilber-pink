import ZilberPink.GradeProjection
import ZilberPink.RealOrbit

/-! The complex grading orbit has twice the dimension of the filtered orbit. -/

namespace ZilberPink.Coordinates

open Matrix Set Function Filter
open scoped Topology
noncomputable section

open Module GradeProjection

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {G : Set (Mat r)}

theorem GradeProjection.ker_bracket_grade (w : ℤ) (a : Fin r → ℤ) (hB : B.det ≠ 0) :
    (bracket (grade w a B)).ker = (off w a B).ker := by
  have hu := isUnit_iff_ne_zero.mpr hB
  ext T
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    apply sandwich_inj hu
    ext i j
    rw [entry w a hB, map_zero, Matrix.zero_apply]
    by_cases he : a i = a j
    · exact if_pos he
    · rw [if_neg he]
      have hx := bracket_coord w a hB T i j
      rw [h, map_zero, Matrix.zero_apply] at hx
      have hn : ((2 * (a i - a j) : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast (show 2 * (a i - a j) ≠ 0 by omega)
      exact (mul_eq_zero.mp hx.symm).resolve_left hn
  · intro h
    apply sandwich_inj hu
    ext i j
    rw [bracket_coord w a hB, map_zero, Matrix.zero_apply]
    by_cases he : a i = a j
    · simp [he]
    · have hx := entry w a hB T i j
      rw [h, map_zero, Matrix.zero_apply, if_neg he] at hx
      rw [← hx, mul_zero]

private theorem off_split (W : Weights a) (hB : B.det ≠ 0) (T : Mat r) :
    off w a B T = negative w B W T + positive w B W T := by
  have hu := isUnit_iff_ne_zero.mpr hB
  apply sandwich_inj hu
  ext i j
  rw [entry w a hB, map_add, Matrix.add_apply, negative_entry w B W hu,
    positive_entry w B W hu]
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

private theorem map_off_eq_sup (W : Weights a) (hB : B.det ≠ 0)
    (hG : RationalGroup G) (hT : hodgeTorus w a B ⊆ G) :
    (lieSpace hG).map (off w a B) =
      (lieSpace hG).map (negative w B W) ⊔ (lieSpace hG).map (positive w B W) := by
  have hu := isUnit_iff_ne_zero.mpr hB
  apply le_antisymm
  · rintro _ ⟨T, ht, rfl⟩
    rw [off_split W hB]
    exact Submodule.add_mem_sup ⟨T, ht, rfl⟩ ⟨T, ht, rfl⟩
  · apply sup_le
    · rintro _ ⟨T, ht, rfl⟩
      refine ⟨_, negative_mem W hB hG hT ht, fixed w a hB ?_⟩
      intro i j hij
      exact (negative_entry w B W hu T i j).trans (if_neg (by omega))
    · rintro _ ⟨T, ht, rfl⟩
      refine ⟨_, positive_mem W hB hG hT ht, fixed w a hB ?_⟩
      intro i j hij
      exact (positive_entry w B W hu T i j).trans (if_neg (by omega))

private theorem opposite_inf (W : Weights a) (hB : B.det ≠ 0) (L : Submodule ℂ (Mat r)) :
    L.map (negative w B W) ⊓ L.map (positive w B W) = ⊥ := by
  have hu := isUnit_iff_ne_zero.mpr hB
  apply bot_unique
  rintro T ⟨⟨X, _, hx⟩, ⟨Y, _, hy⟩⟩
  change T = 0
  apply sandwich_inj hu
  ext i j
  rw [map_zero, Matrix.zero_apply]
  by_cases h : a i < a j
  · rw [← hy, positive_entry w B W hu, if_neg h.not_gt]
  · rw [← hx, negative_entry w B W hu, if_neg h]

private theorem finrank_le_of_conj {U V : Submodule ℂ (Mat r)}
    (h : ∀ X ∈ U, X.map (starRingEnd ℂ) ∈ V) : finrank ℂ U ≤ finrank ℂ V := by
  let f : U →ₗ[ℝ] V :=
    { toFun := fun X => ⟨X.val.map (starRingEnd ℂ), h X.val X.property⟩
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hi : Injective f := by
    intro X Y he
    apply Subtype.ext
    ext i j
    have hx := congrArg (fun Z : V => star (Z.val i j)) he
    change star (star (X.val i j)) = star (star (Y.val i j)) at hx
    simpa only [star_star] using hx
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_real_of_complex U, finrank_real_of_complex V] at hd
  omega

private theorem opposite_finrank (W : Weights a) (hG : RationalGroup G)
    (hB : Polarized w a Q B) :
    finrank ℂ ((lieSpace hG).map (negative w B W)) =
      finrank ℂ ((lieSpace hG).map (positive w B W)) := by
  have hc (X : Mat r) : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by
    ext; simp
  apply le_antisymm <;> apply finrank_le_of_conj
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨_, hG.conj_mem_lie hX, ?_⟩
    rw [positive_eq_conj W hB, hc]
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨_, hG.conj_mem_lie hX, ?_⟩
    rw [positive_eq_conj W hB, hc]

/-- The complex rank of the commutator with the grading counts both
opposite directions for each complex direction of the flag orbit. -/
theorem grading_orbit_rank (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) :
    (finrank ℂ ((lieSpace hG).map (bracket (grade w a B))) : ℤ) =
      2 * Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨W⟩ := exists_weights a
  have hb := Filtered.map_add_kernel (bracket (grade w a B)) (lieSpace hG)
  have ho := Filtered.map_add_kernel (off w a B) (lieSpace hG)
  have hn := Filtered.map_add_kernel (negative w B W) (lieSpace hG)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    ((lieSpace hG).map (negative w B W)) ((lieSpace hG).map (positive w B W))
  rw [ker_bracket_grade w a hB.basis] at hb
  rw [negative_ker W hB.basis] at hn
  rw [← map_off_eq_sup W hB.basis hG hT, opposite_inf W hB.basis,
    finrank_bot, ← opposite_finrank W hG hB] at hs
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates
