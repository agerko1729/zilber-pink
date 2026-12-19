import ZilberPink.ABGOrbit
import ZilberPink.ABGDigits

/-!
# Index of a linear map diagonal in dyadic lattice coordinates
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

variable {F ι : Type} [AddCommGroup F] [Module R F] [Fintype ι]

theorem diagonal_index (f : E →ₗ[R] F) (X : E ≃ₗ[R] (ι → R)) (Y : F ≃ₗ[R] (ι → R))
    (a : ι → R) (hne : ∀ i, a i ≠ 0) (hd : ∀ x i, Y (f x) i = a i * X x i) :
    let t := ∑ i, (a i).valuation
    f.range.toAddSubgroup.index = 2^t ∧ multiples F t ≤ f.range := by
  let m := fun i => (a i).valuation
  have he : f.range.toAddSubgroup = (reduce Y m).ker := by
    ext y
    rw [reduce_ker]
    constructor
    · rintro ⟨x,rfl⟩ i
      exact (digit_dvd _ (hne i) _).mpr ⟨X x i,hd x i⟩
    intro h
    choose z hz using fun i => (digit_dvd _ (hne i) _).mp (h i)
    refine ⟨X.symm z,Y.injective (funext fun i => ?_)⟩
    rw [hd,X.apply_symm_apply,hz]
  refine ⟨he ▸ reduce_index Y m,?_⟩
  intro x hx
  change x ∈ f.range.toAddSubgroup
  rw [he,reduce_ker]
  intro i
  have hi : m i ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hh : x ∈ (reduce Y (fun _ => m i)).ker := by
    rw [ker_uniform]
    exact multiples_antitone hi hx
  exact (reduce_ker _ _ _).mp hh i

theorem diagonal_of_basis (f : E →ₗ[R] F) (b : Basis ι R E) (c : Basis ι R F) (a : ι → R)
    (h : ∀ i, f (b i) = a i • c i) (x : E) (i : ι) : c.equivFun (f x) i = a i * b.equivFun x i := by
  classical
  have he : (c.coord i).comp f = a i • b.coord i := by
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,h,map_smul,Basis.coord_apply,Basis.repr_self_apply]
    by_cases he : j = i <;> simp [he]
  simpa only [Basis.equivFun_apply,Basis.coord_apply,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
    using DFunLike.congr_fun he x


end
end ZilberPink.DyadicOrbit
