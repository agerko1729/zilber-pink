import ZilberPink.GradeProjection
import ZilberPink.OrbitRank

/-!
# Normalizing directions modulo the flag stabilizer

The commutator with the grading is invertible on its image. On
the intersection of that image with any invariant subspace it
is still injective, hence surjective by finite dimensionality.
Thus if a commutator lies in the subspace, so does the entire
off-block part of its preimage.
-/

namespace ZilberPink.Coordinates.GradeProjection

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B X Y : Mat r} {R U : Submodule ℂ (Mat r)}

private theorem off_eq_of_bracket_eq (hB : B.det ≠ 0)
    (he : bracket (grade w a B) X = bracket (grade w a B) Y) :
    off w a B X = off w a B Y := by
  apply sandwich_inj (isUnit_iff_ne_zero.mpr hB)
  ext i j
  rw [entry w a hB, entry w a hB]
  by_cases h : a i = a j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have hn : ((2 * (a i - a j) : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 2 * (a i - a j) ≠ 0 by omega)
    apply mul_left_cancel₀ hn
    rw [← bracket_coord w a hB, ← bracket_coord w a hB, he]

private theorem off_eq_of_mem_range (hB : B.det ≠ 0)
    (hx : X ∈ (bracket (grade w a B)).range) : off w a B X = X := by
  obtain ⟨T, rfl⟩ := hx
  apply fixed w a hB
  intro i j hij
  change sandwich B⁻¹ B (bracket (grade w a B) T) i j = 0
  rw [bracket_coord w a hB, hij, sub_self, mul_zero, Int.cast_zero, zero_mul]

theorem off_mem_of_bracket_mem (hB : B.det ≠ 0)
    (hu : ∀ Y ∈ R, bracket (grade w a B) Y ∈ R)
    (hx : bracket (grade w a B) X ∈ R) : off w a B X ∈ R := by
  let D := bracket (grade w a B)
  let P := R ⊓ D.range
  let L : P →ₗ[ℂ] P := (D.comp P.subtype).codRestrict P
    (fun t => ⟨hu _ t.property.1, t, rfl⟩)
  have hi : Function.Injective L := by
    intro x y he
    have hh : D x = D y := congrArg Subtype.val he
    have h := off_eq_of_bracket_eq hB hh
    rw [off_eq_of_mem_range hB x.property.2, off_eq_of_mem_range hB y.property.2] at h
    exact Subtype.ext h
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi ⟨D X, hx, X, rfl⟩
  have he : D X = D y := (congrArg Subtype.val hy).symm
  rw [off_eq_of_bracket_eq hB he, off_eq_of_mem_range hB y.property.2]
  exact y.property.1

theorem sub_off_mem_parabolic (w : ℤ) (a : Fin r → ℤ) (hB : B.det ≠ 0) (X : Mat r) :
    X - off w a B X ∈ parabolicSpace a B := by
  apply (lowerCoordinates_eq_zero_iff a B _ (isUnit_iff_ne_zero.mpr hB)).mp
  funext ij
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  have hn : a i ≠ a j := (Finset.mem_filter.mp hij).2.ne
  change sandwich B⁻¹ B (X - off w a B X) i j = 0
  rw [map_sub, Matrix.sub_apply, entry w a hB, if_neg hn, sub_self]

/-- A normalizing direction has a representative in the graded
Lie subspace modulo the stabilizer of the filtration. -/
theorem exists_of_normalizes (hB : B.det ≠ 0) (hg : grade w a B ∈ R)
    (hu : ∀ Y ∈ R, bracket (grade w a B) Y ∈ R)
    (hn : ∀ Y ∈ R, X * Y - Y * X ∈ R) :
    ∃ T ∈ R, X - T ∈ parabolicSpace a B := by
  have hm : bracket (grade w a B) X ∈ R := by
    change grade w a B * X - X * grade w a B ∈ R
    simpa only [neg_sub] using R.neg_mem (hn _ hg)
  exact ⟨off w a B X, off_mem_of_bracket_mem hB hu hm, sub_off_mem_parabolic w a hB X⟩

theorem le_sup_of_normalizes (hB : B.det ≠ 0) (hg : grade w a B ∈ R)
    (hr : ∀ X ∈ R, ∀ Y ∈ R, X * Y - Y * X ∈ R)
    (hn : ∀ X ∈ U, ∀ Y ∈ R, X * Y - Y * X ∈ R) :
    U ≤ R ⊔ parabolicSpace a B := by
  intro X hX
  obtain ⟨T, ht, hp⟩ := exists_of_normalizes hB hg (hr _ hg) (hn X hX)
  exact Submodule.mem_sup.mpr ⟨T, ht, X - T, hp, add_sub_cancel T X⟩

theorem rank_le_of_normalizes (hB : B.det ≠ 0) (hg : grade w a B ∈ R)
    (hr : ∀ X ∈ R, ∀ Y ∈ R, X * Y - Y * X ∈ R)
    (hn : ∀ X ∈ U, ∀ Y ∈ R, X * Y - Y * X ∈ R) :
    Filtered.rank (parabolicSpace a B) U ≤ Filtered.rank (parabolicSpace a B) R := by
  let P := parabolicSpace a B
  have h : U ⊔ P ≤ R ⊔ P := sup_le (le_sup_of_normalizes hB hg hr hn) le_sup_right
  have hh := Submodule.finrank_mono h
  have hU := Submodule.finrank_sup_add_finrank_inf_eq U P
  have hR := Submodule.finrank_sup_add_finrank_inf_eq R P
  change Filtered.rank P U ≤ Filtered.rank P R
  unfold Filtered.rank
  omega

end ZilberPink.Coordinates.GradeProjection
