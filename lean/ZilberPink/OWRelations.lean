import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Simultaneous interpolation of a finite list of vectors

When all linear relations in one list hold in the other,
a single linear map sends every entry to its counterpart.
-/

namespace ZilberPink.OrbitDescent

variable {K E β : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype β]

theorem exists_linear_of_relations (u v : β → E)
    (h : ∀ c : β → K, ∑ j, c j • u j = 0 → ∑ j, c j • v j = 0) :
    ∃ T : E →ₗ[K] E, ∀ j, T (u j) = v j := by
  classical
  let U := Fintype.linearCombination K u
  let V := Fintype.linearCombination K v
  have he (a b : β → K) (hab : U a = U b) : V a = V b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply h
    change U (a - b) = 0
    rw [map_sub, hab, sub_self]
  obtain ⟨g, hg⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  obtain ⟨T, hT⟩ := (V.comp g).exists_extend
  have ht (c : β → K) : T (U c) = V c := by
    have hg' : U (g (U.rangeRestrict c)) = U c :=
      congrArg Subtype.val (LinearMap.congr_fun hg (U.rangeRestrict c))
    exact (LinearMap.congr_fun hT (U.rangeRestrict c)).trans (he _ _ hg')
  refine ⟨T, fun j => ?_⟩
  simpa only [U, V, Fintype.linearCombination_apply_single, one_smul] using ht (Pi.single j 1)

end ZilberPink.OrbitDescent
