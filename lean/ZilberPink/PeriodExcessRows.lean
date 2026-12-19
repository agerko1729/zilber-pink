import ZilberPink.FlagRank
import ZilberPink.InjectiveSection

/-!
# Completing a differential by as many affine coordinates as its nullity
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace PeriodExcess
open Module
variable {n d k l : ℕ}

def select (q : Fin l → Fin n) : Vec n →L[ℂ] Vec l :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (q i)

theorem exists_select (H : Vec d →ₗ[ℂ] Vec n) (h : Injective H) :
    ∃ q : Fin d → Fin n, Injective (select q ∘ H) := by
  let A := LinearMap.toMatrix' H
  have hA : A.mulVecLin = H := LinearMap.ext fun v => LinearMap.toMatrix'_mulVec H v
  have hr : d ≤ A.rank := by
    change d ≤ finrank ℂ A.mulVecLin.range
    rw [hA,LinearMap.finrank_range_of_inj h,finrank_pi,Fintype.card_fin]
  obtain ⟨q,hq⟩ := FlagRank.independent_rows A hr
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hq
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hu
  refine ⟨q,fun x y he => hi ?_⟩
  change (select q) (A.mulVecLin x) = (select q) (A.mulVecLin y)
  rw [hA]
  exact he

theorem complement (F : Vec d →L[ℂ] Vec k) (G : Vec d →L[ℂ] Vec n) (hG : Injective G) :
    ∃ q : Fin (finrank ℂ F.toLinearMap.ker) → Fin n, Injective (F.prod ((select q).comp G)) := by
  let K := F.toLinearMap.ker
  let e := (finBasis ℂ K).equivFun
  let H := G.toLinearMap.comp (K.subtype.comp e.symm.toLinearMap)
  obtain ⟨q,hq⟩ := exists_select H (hG.comp (Subtype.val_injective.comp e.symm.injective))
  have hi : Injective (fun x : K => select q (G x.val)) := by
    intro x y he
    apply e.injective
    apply hq
    change select q (G (e.symm (e x)).val) = select q (G (e.symm (e y)).val)
    simpa only [LinearEquiv.symm_apply_apply] using he
  refine ⟨q,fun a b he => ?_⟩
  have hx : a-b ∈ K := by
    change F (a-b) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Prod.fst he
  have hy : (⟨a-b,hx⟩ : K) = 0 := by
    apply hi
    change select q (G (a-b)) = select q (G 0)
    rw [map_sub,map_sub,map_zero,map_zero,sub_eq_zero]
    exact congrArg Prod.snd he
  exact sub_eq_zero.mp (congrArg Subtype.val hy)

end PeriodExcess
end
end ZilberPink.Coordinates
