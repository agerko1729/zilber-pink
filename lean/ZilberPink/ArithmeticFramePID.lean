import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
noncomputable section

open Matrix Module
variable {R I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Fintype I] [Fintype J]

/-- The columns selected by B still generate the full image. Their
independence is certified by a diagonal minor after a row operation. -/
theorem factor (A : Matrix J I R) :
    ∃ (k : ℕ) (B : Matrix I (Fin k) R) (C : Matrix (Fin k) I R)
      (U : Matrix (Fin k) J R) (a : Fin k → R),
      A*B*C = A ∧ U*(A*B) = diagonal a ∧ ∀ i, a i ≠ 0 := by
  classical
  let L := A.mulVecLin.range
  obtain ⟨k,F⟩ := L.smithNormalForm (Pi.basisFun R J)
  choose b hb using fun i => (F.bN i).property
  let B : Matrix I (Fin k) R := fun j i => b i j
  have he (i : Fin k) : (A*B).col i = (F.bN i).val := hb i
  let v (i : I) : L := ⟨A.col i,Pi.single i 1,by simp⟩
  let C : Matrix (Fin k) I R := fun j i => F.bN.repr (v i) j
  let u : (J → R) →ₗ[R] (Fin k → R) := LinearMap.pi fun i => F.bM.coord (F.f i)
  let U := LinearMap.toMatrix' u
  refine ⟨k,B,C,U,F.a,?_,?_,?_⟩
  · ext j i
    have h := congrArg L.subtype (F.bN.sum_repr (v i))
    rw [map_sum] at h
    simp only [map_smul,Submodule.subtype_apply,← he] at h
    have ht := congrFun h j
    change ∑ s, (A*B) j s * F.bN.repr (v i) s = A j i
    rw [Finset.sum_apply] at ht
    exact (Finset.sum_congr rfl (fun s _ => mul_comm _ _)).trans ht
  · ext i j
    change U.mulVec ((A*B).col j) i = diagonal F.a i j
    rw [he,show U = LinearMap.toMatrix' u from rfl,LinearMap.toMatrix'_mulVec]
    change F.bM.repr (F.bN j).val (F.f i) = _
    rw [F.snf,map_smul,F.bM.repr_self]
    by_cases h : i = j
    · subst j; simp
    · simp [h,F.f.injective.eq_iff]
  · intro i h
    apply F.bN.ne_zero i
    exact Subtype.ext (by rw [F.snf,h,zero_smul];rfl)

end
end ZilberPink.ArithmeticFrame
