import ZilberPink.DetectorWeight
import ZilberPink.DetectorPairing

/-!
# The tensor space of weight zero

Keep the words of even total Hodge weight. In each degree, subtract
half its total weight from the two Hodge indices (a Tate twist). The
new first index is half the circle weight. This construction keeps
even-weight words for odd as well as even original weights.
-/

namespace ZilberPink.Coordinates.Twist

open Tensor

variable (r m k : ℕ) (w : ℤ)

/-- Parity is independent of the adapted frame. -/
abbrev EWord := {s : Word r m k // (degree s : ℤ) * w % 2 = 0}

/-- Rank of the direct sum after dropping all odd-weight summands. -/
noncomputable def size : ℕ := Fintype.card (EWord r m k w)

noncomputable def enum : Fin (size r m k w) ≃ EWord r m k w :=
  (Fintype.equivFin _).symm

noncomputable def idx (j : Fin (size r m k w)) : Word r m k := (enum r m k w j).val

theorem inj : Function.Injective (idx r m k w) :=
  Subtype.val_injective.comp (enum r m k w).injective

variable {r}

noncomputable def tag (a : Fin r → ℤ) (j : Fin (size r m k w)) : ℤ :=
  weight w a (idx r m k w j) / 2

theorem tag_eq (a : Fin r → ℤ) (j : Fin (size r m k w)) :
    2 * tag m k w a j = weight w a (idx r m k w j) := by
  have h : (degree (idx r m k w j) : ℤ) * w % 2 = 0 := (enum r m k w j).property
  unfold tag
  rw [weight_eq]
  omega

/-- Restrict the tensor action to the selected degrees. -/
noncomputable def rep (A : Mat r) : Mat (size r m k w) :=
  (rho m k A).submatrix (idx r m k w) (idx r m k w)

@[simp] theorem rep_one : rep m k w (1 : Mat r) = 1 := by
  ext i j
  simp only [rep, rho_one, Matrix.submatrix_apply, Matrix.one_apply, (inj r m k w).eq_iff]

noncomputable def proj (v : Word r m k → ℂ) : Fin (size r m k w) → ℂ :=
  v ∘ idx r m k w

theorem mem_range_idx {s : Word r m k} :
    s ∈ Set.range (idx r m k w) ↔ (degree s : ℤ) * w % 2 = 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (enum r m k w i).property
  · intro h
    obtain ⟨i, hi⟩ := (enum r m k w).surjective ⟨s, h⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- Zeros outside the retained degrees let us sum over integer indices. -/
theorem sum_idx (f : Word r m k → ℂ) (hf : ∀ s, f s ≠ 0 → (degree s : ℤ) * w % 2 = 0) :
    ∑ i, f (idx r m k w i) = ∑ s, f s := by
  classical
  rw [← Finset.sum_image (inj r m k w).injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hn
  by_contra h
  obtain ⟨i, hi⟩ := (mem_range_idx m k w).mpr (hf s h)
  exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)

theorem rep_mulVec (A : Mat r) (v : Word r m k → ℂ) :
    (rep m k w A).mulVec (proj m k w v) = proj m k w ((rho m k A).mulVec v) := by
  funext i
  apply sum_idx m k w (fun s => rho m k A (idx r m k w i) s * v s)
  intro s h
  rw [← degree_eq_of_rho_ne_zero (left_ne_zero_of_mul h)]
  exact (enum r m k w i).property

theorem rep_mul (A B : Mat r) : rep m k w (A * B) = rep m k w A * rep m k w B := by
  ext i j
  simp only [rep, rho_mul, Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply sum_idx m k w (fun s => rho m k A (idx r m k w i) s * rho m k B s (idx r m k w j))
  intro s h
  rw [← degree_eq_of_rho_ne_zero (left_ne_zero_of_mul h)]
  exact (enum r m k w i).property

theorem rep_det {A : Mat r} (hA : A.det ≠ 0) : (rep m k w A).det ≠ 0 := by
  have he : rep m k w A⁻¹ * rep m k w A = 1 := by
    rw [← rep_mul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA), rep_one]
  intro hz
  have h := congrArg Matrix.det he
  simp [Matrix.det_mul, hz] at h

theorem rep_inv {A : Mat r} (hA : A.det ≠ 0) :
    rep m k w A⁻¹ = (rep m k w A)⁻¹ := by
  have he : rep m k w A⁻¹ * rep m k w A = 1 := by
    rw [← rep_mul, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA), rep_one]
  have h := congrArg (· * (rep m k w A)⁻¹) he
  dsimp only at h
  rwa [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rep_det m k w hA)),
    mul_one, one_mul] at h

theorem rep_transpose (A : Mat r) : rep m k w A.transpose = (rep m k w A).transpose := by
  unfold rep
  rw [rho_transpose]
  rfl

theorem rep_conj (A : Mat r) :
    rep m k w (A.map (starRingEnd ℂ)) = (rep m k w A).map (starRingEnd ℂ) := by
  unfold rep
  rw [rho_conj]
  rfl

end ZilberPink.Coordinates.Twist
