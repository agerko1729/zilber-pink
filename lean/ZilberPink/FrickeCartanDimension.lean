import ZilberPink.FrickeCartanRoots
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# The dimension of a semisimple monodromy Lie algebra
-/

namespace ZilberPink.Fuchsian.FrickeCartan

open Module Set LieAlgebra LieModule LieAlgebra.IsKilling
noncomputable section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSemisimple ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

theorem dimension_eq_roots : finrank ℂ L = finrank ℂ H + H.root.card := by
  classical
  let v : Unit ⊕ H.root → (H → ℂ) := Sum.elim (fun _ => 0) (fun i => i.val)
  have hv : Function.Injective v := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (LieSubalgebra.isNonZero_coe_root j h.symm).elim
    · exact (LieSubalgebra.isNonZero_coe_root i h).elim
    exact congrArg Sum.inr (Subtype.ext (DFunLike.coe_injective h))
  let U (i) := rootSpace H (v i)
  let W (i) := (U i).toSubmodule
  have ht : ⨆ i, U i = ⊤ := by
    rw [eq_top_iff, ← iSup_genWeightSpace_eq_top' ℂ H L]
    refine iSup_le fun α => ?_
    by_cases h : α.IsZero
    · rw [h.eq]
      exact le_iSup U (.inl ())
    exact le_iSup U (.inr ⟨α,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have hd : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr ((iSupIndep_genWeightSpace ℂ H L).comp hv))
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr ht)
  have hi (i : Unit) : finrank ℂ (W (.inl i)) = finrank ℂ H := by
    change finrank ℂ (rootSpace H 0).toSubmodule = _
    rw [rootSpace_zero_eq,LieSubalgebra.coe_toLieSubmodule]
    rfl
  have hj (j : H.root) : finrank ℂ (W (.inr j)) = 1 :=
    finrank_rootSpace_eq_one _ (LieSubalgebra.isNonZero_coe_root j)
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hd).finrank_eq,finrank_directSum,Fintype.sum_sum_type]
  simp [hi,hj]

theorem dimensions (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsSemisimple ℂ L] :
    finrank ℂ L ≤ 3 ∨ finrank ℂ L = 6 ∨ 8 ≤ finrank ℂ L := by
  obtain ⟨x,hx⟩ := exists_isCartanSubalgebra_engel ℂ L
  let H := LieSubalgebra.engel ℂ x
  letI : H.IsCartanSubalgebra := hx
  obtain ⟨t,ht,hk,hu⟩ := root_count (rootSystem H)
  rw [Fintype.card_coe] at ht
  rw [Subspace.dual_finrank_eq] at hk hu
  rw [dimension_eq_roots H,ht]
  omega

end
end ZilberPink.Fuchsian.FrickeCartan
