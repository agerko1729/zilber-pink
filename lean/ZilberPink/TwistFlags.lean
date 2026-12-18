import ZilberPink.FilteredDetector
import ZilberPink.Twist

/-!
# Filtrations and changes of marking on the weight-zero tensor space

A triangular operator on the original filtration is triangular in
the twisted indices. An operator preserving the Hodge grading
preserves the twisted grading. These facts imply independence of
the filtration frame and compatibility with changes of marking.
-/

namespace ZilberPink.Coordinates.Twist

variable {r : ℕ} (m k : ℕ) (w : ℤ) {a : Fin r → ℤ} {A B D S T : Mat r}

/-- A triangular operator cannot lower the twisted Hodge index. -/
theorem rep_zero_of_tag_lt (hT : ∀ i j, a i < a j → T i j = 0)
    {i j : Fin (size r m k w)} (hij : tag m k w a i < tag m k w a j) :
    rep m k w T i j = 0 := by
  apply Tensor.rho_zero_of_weight_lt (w := w) hT
  rw [← tag_eq, ← tag_eq]
  omega

/-- A block diagonal operator preserves each twisted Hodge index. -/
theorem rep_zero_of_tag_ne (hT : ∀ i j, a i ≠ a j → T i j = 0)
    {i j : Fin (size r m k w)} (hij : tag m k w a i ≠ tag m k w a j) :
    rep m k w T i j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact rep_zero_of_tag_lt m k w (fun u v huv => hT u v huv.ne) h
  · have he : rep m k w T.transpose j i = 0 :=
      rep_zero_of_tag_lt m k w (fun u v huv => hT v u huv.ne') h
    rwa [rep_transpose] at he

theorem step_le (hB : B.det ≠ 0) (hf : ∀ p, step a S p ⊆ step a B p) (p : ℤ) :
    step (tag m k w a) (rep m k w S) p ⊆ step (tag m k w a) (rep m k w B) p := by
  have hT (i j : Fin r) (hij : a i < a j) : (B⁻¹ * S) i j = 0 :=
    (mem_step_iff a B (isUnit_iff_ne_zero.mpr hB) _ _).mp
      (hf _ (column_mem_step a S j)) i hij.not_ge
  rintro _ ⟨u, hu, rfl⟩
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (rep_det m k w hB)) _ _).mpr
  intro i hi
  rw [Matrix.mulVec_mulVec, ← rep_inv m k w hB, ← rep_mul]
  change (∑ j, rep m k w (B⁻¹ * S) i j * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ tag m k w a j
  · rw [rep_zero_of_tag_lt m k w hT ((lt_of_not_ge hi).trans_le hj), zero_mul]
  · rw [hu j hj, mul_zero]

/-- Two frames defining the same filtration also do so after twisting. -/
theorem step_eq (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hf : ∀ p, step a S p = step a B p) (p : ℤ) :
    step (tag m k w a) (rep m k w S) p = step (tag m k w a) (rep m k w B) p :=
  Set.Subset.antisymm (step_le m k w hB (fun q => (hf q).le) p)
    (step_le m k w hS (fun q => (hf q).ge) p)

theorem mapsTo_piece (hD : D.det ≠ 0)
    (hf : ∀ p, Set.MapsTo A.mulVec (piece a B p) (piece a D p)) (p : ℤ) :
    Set.MapsTo (rep m k w A).mulVec
      (piece (tag m k w a) (rep m k w B) p) (piece (tag m k w a) (rep m k w D) p) := by
  have hT (i j : Fin r) (hij : a i ≠ a j) : (D⁻¹ * A * B) i j = 0 := by
    obtain ⟨u, hu, he⟩ := hf _ (column_in_piece a B j)
    have h := congrArg (D⁻¹).mulVec he
    rw [Matrix.mulVec_mulVec, D.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hD),
      Matrix.one_mulVec, Matrix.mulVec_mulVec] at h
    exact (congrFun h i).symm.trans (hu i hij)
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(rep m k w (D⁻¹ * A * B)).mulVec u, ?_, ?_⟩
  · intro i hi
    change (∑ j, rep m k w (D⁻¹ * A * B) i j * u j) = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : tag m k w a j = p
    · rw [rep_zero_of_tag_ne m k w hT (i := i) (j := j) (fun he => hi (he.trans hj)), zero_mul]
    · rw [hu j hj, mul_zero]
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← rep_mul, ← rep_mul, ← mul_assoc,
      ← mul_assoc, D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD), one_mul]

/-- Invertible transport of the original Hodge pieces induces
invertible transport of the twisted pieces. -/
theorem map_piece (hB : B.det ≠ 0) (hD : D.det ≠ 0) (hA : A.det ≠ 0)
    (hf : ∀ p, A.mulVec '' piece a B p = piece a D p) (p : ℤ) :
    (rep m k w A).mulVec '' piece (tag m k w a) (rep m k w B) p =
      piece (tag m k w a) (rep m k w D) p := by
  have hf' (q : ℤ) : Set.MapsTo A.mulVec (piece a B q) (piece a D q) :=
    fun x hx => (hf q).subset ⟨x, hx, rfl⟩
  have hr (q : ℤ) : Set.MapsTo (A⁻¹).mulVec (piece a D q) (piece a B q) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := (hf q).symm.subset hx
    rwa [Matrix.mulVec_mulVec, A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mapsTo_piece m k w hD hf' p hx
  · intro y hy
    refine ⟨(rep m k w A⁻¹).mulVec y, mapsTo_piece m k w hB hr p hy, ?_⟩
    rw [Matrix.mulVec_mulVec, ← rep_mul, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA),
      rep_one, Matrix.one_mulVec]

end ZilberPink.Coordinates.Twist
