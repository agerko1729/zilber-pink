import Mathlib.Data.Fin.Tuple.Basic
import ZilberPink.Chow

/-!
# Numerical content of the tangent comparison

The map in `Chow.Tangents` is existential and has no prescribed
relation to the loci. For nonnegative source and orbit dimensions
the rank inequality alone gives such a map, by projection onto
the first coordinates. Establishing that inequality for actual
geometric loci still requires a separate argument.
-/

namespace ZilberPink.Chow

open Module

variable {P : Type} {a d : Set P → ℤ} {Z L : Set P}

/-- An abstract projection realizes the requested kernel and range
dimensions once the numerical inequality is known. -/
theorem tangents_of_rank (hZ : 0 ≤ d Z) (hL : 0 ≤ a L) (h : RankEstimate a d Z L) :
    Tangents a d Z L := by
  let s := (d Z).toNat
  let u := (a L).toNat
  let M : (Fin (u + s) → ℂ) →ₗ[ℂ] (Fin u → ℂ) :=
    { toFun := fun v i => v (Fin.castAdd s i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hm : Function.Surjective M := by
    intro v
    refine ⟨Fin.append v 0, ?_⟩
    funext i
    exact Fin.append_left v 0 i
  have hr : finrank ℂ (LinearMap.range M) = u := by
    rw [LinearMap.range_eq_top.mpr hm, finrank_top]
    simp
  have hk : finrank ℂ (LinearMap.ker M) = s := by
    have he := M.finrank_range_add_finrank_ker
    rw [hr] at he
    simpa using he
  let b := finBasisOfFinrankEq ℂ (LinearMap.ker M) hk
  refine ⟨s, u + s, u, M, b, b.linearIndependent, ?_, ?_, ?_⟩
  · exact (Int.toNat_of_nonneg hZ).ge
  · rw [hr]
    exact (Int.toNat_of_nonneg hL).ge
  · simpa only [Nat.cast_add, s, u, Int.toNat_of_nonneg hZ, Int.toNat_of_nonneg hL]
      using (show a L + d Z ≤ d L + a Z from h)

theorem tangents_iff_rank (hZ : 0 ≤ d Z) (hL : 0 ≤ a L) :
    Tangents a d Z L ↔ RankEstimate a d Z L :=
  ⟨rank_of_tangents, tangents_of_rank hZ hL⟩

end ZilberPink.Chow
