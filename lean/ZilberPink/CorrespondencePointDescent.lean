import ZilberPink.CorrespondencePointLie
import ZilberPink.MTBlock
import ZilberPink.MNDescent
import ZilberPink.RationalLieSpace

/-!
# Rational intertwiners of the two traceless projections
-/

namespace ZilberPink.Legendre.Coupled

open Coordinates HodgeSum
noncomputable section

def hom (J : Submodule ℂ (Mat (2+2))) : Submodule ℂ (Mat 2) where
  carrier := {Y | ∀ T U, block T U ∈ J → Y * freePart T = freePart U * Y}
  zero_mem' := fun _ _ _ => by rw [zero_mul,mul_zero]
  add_mem' := fun hu hv T U h => by rw [add_mul,mul_add,hu T U h,hv T U h]
  smul_mem' := fun a _ h T U hu => by rw [smul_mul_assoc,mul_smul_comm,h T U hu]

theorem free_map (σ : ℂ ≃+* ℂ) (T : Mat 2) : (freePart T).map σ = freePart (T.map σ) := by
  ext i j
  have he : σ (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  by_cases h : i = j <;> simp [freePart,Matrix.trace,Fin.sum_univ_two,he,h]

theorem rational_hom {G : Set (Mat (2+2))} (hG : RationalGroup G) {T : Mat 2}
    (hT : T ∈ hom (lieSpace hG)) (ht : T.det ≠ 0) :
    ∃ e : RationalChange 2, e.l ∈ hom (lieSpace hG) := by
  refine exists_rationalChange_of_submodule _ ?_ hT ht
  intro σ Y hY A B hAB
  have he := hG.map_mem_lie σ.symm hAB
  have hm : block (A.map σ.symm) (B.map σ.symm) ∈ lieSpace hG := by
    rw [show block (A.map σ.symm) (B.map σ.symm) = (block A B).map σ.symm from
      (block_map A B σ.symm.toRingHom).symm]
    exact he
  have hu := congrArg (fun X : Mat 2 => X.map σ) (hY _ _ hm)
  have hv (X : Mat 2) : (X.map σ.symm).map σ = X := by ext i j; simp
  simpa only [Matrix.map_mul,free_map,hv] using hu

end
end ZilberPink.Legendre.Coupled
