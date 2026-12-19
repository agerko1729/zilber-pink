import ZilberPink.MONormal

/-!
# Weil adjoints of loop operators

The Weil operator normalizes algebraic monodromy. Conjugating
the inverse of a loop operator by the inverse Weil operator
therefore gives an element of algebraic monodromy.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {e : RationalChange r}

theorem exists_matrixClosure_adjoint {Γ : Subgroup (RationalChange r)} (hle : Γ ≤ V.monodromyGroup z)
    (hc : torusOperator V.weight V.label (V.H z z) Complex.I ∈ groupNormalizer (matrixClosure Γ))
    (he : e ∈ Γ) :
    ∃ T ∈ matrixClosure Γ, e.l.conjTranspose * weilForm V.weight V.label (V.Q z) (V.H z z) =
      weilForm V.weight V.label (V.Q z) (V.H z z) * T := by
  let C := torusOperator V.weight V.label (V.H z z) Complex.I
  let P := ((V.Q z).map (algebraMap ℚ ℂ)).transpose
  change C ∈ groupNormalizer (matrixClosure Γ) at hc
  have hi := (rational_matrixClosure Γ).rational_groupNormalizer.inv_mem hc
  have hu := isUnit_iff_ne_zero.mpr hc.1
  have he' : e.v ∈ matrixClosure Γ := mem_matrixClosure _ (Γ.inv_mem he)
  have hm := hi.2 _ he'
  rw [C.nonsing_inv_nonsing_inv hu] at hm
  refine ⟨C⁻¹ * e.v * C, hm, ?_⟩
  have hr : e.l.conjTranspose = e.l.transpose := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat j i
    simp [← hq]
  have hp : e.l.conjTranspose * P * e.l = P := by
    obtain ⟨γ, he⟩ := hle he
    have ht := (pairing_isometry_iff _ _ _).mp (V.transportChange_isometry γ)
    rw [he] at ht
    simpa only [hr, P, transpose_mul, transpose_transpose, mul_assoc] using congrArg transpose ht
  have hh : e.l.conjTranspose * P = P * e.v := by
    simpa only [mul_assoc, e.lv, mul_one] using congrArg (· * e.v) hp
  change e.l.conjTranspose * (P * C) = (P * C) * (C⁻¹ * e.v * C)
  rw [← mul_assoc, hh]
  simp only [mul_assoc, C.mul_nonsing_inv_cancel_left _ hu]

theorem exists_monodromy_adjoint (h : V.NormalMonodromy z) (he : e ∈ V.monodromyGroup z) :
    ∃ T ∈ V.algebraicMonodromy z, e.l.conjTranspose * weilForm V.weight V.label (V.Q z) (V.H z z) =
      weilForm V.weight V.label (V.Q z) (V.H z z) * T := by
  apply V.exists_matrixClosure_adjoint le_rfl _ he
  exact h (V.torus_subset_genericGroup z
    (torusOperator_mem _ _ _ (V.polarized _ _ (V.covers z)).basis Complex.I_ne_zero))

end ZilberPink.Coordinates.Variation
