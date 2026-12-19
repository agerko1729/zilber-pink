import ZilberPink.TowerBasisWeights
import ZilberPink.TowerBasisSelect

/-! # Changing a basis while preserving several filtrations -/

namespace ZilberPink.Filtered

open Module

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]

def AdaptedBasis (b : Basis ι K E) (W : ℤ → Submodule K E) (a : ι → ℤ) : Prop :=
  ∀ j x, x ∈ W j ↔ ∀ i, j < a i → b.coord i x = 0

variable {b c : Basis ι K E} {W : ℤ → Submodule K E} {a : ι → ℤ}

omit [Fintype ι] in
theorem AdaptedBasis.column (h : AdaptedBasis b W a) (i : ι) : b i ∈ W (a i) := by
  classical
  refine (h _ _).mpr fun j hj => ?_
  have he : i ≠ j := by rintro rfl;exact hj.ne rfl
  simp [Basis.coord_apply,he]

theorem mem_of_coord (hm : Monotone W) (hc : ∀ i, c i ∈ W (a i)) {x : E} {j : ℤ}
    (h : ∀ i, j < a i → c.coord i x = 0) : x ∈ W j := by
  rw [← c.sum_repr x]
  refine (W j).sum_mem fun i _ => ?_
  by_cases hi : a i ≤ j
  · exact (W j).smul_mem _ (hm hi (hc i))
  rw [← Basis.coord_apply,h i (lt_of_not_ge hi),zero_smul]
  exact (W j).zero_mem

theorem AdaptedBasis.change [FiniteDimensional K E] (h : AdaptedBasis b W a) (hm : Monotone W)
    (hc : ∀ i, c i ∈ W (a i)) : AdaptedBasis c W a := by
  let f := b.equivFun.trans c.equivFun.symm
  have he (i x) : c.coord i (f x) = b.coord i x := by
    change c.equivFun (c.equivFun.symm (b.equivFun x)) i = b.equivFun x i
    rw [LinearEquiv.apply_symm_apply]
  intro j x
  have ht : (W j).map f.toLinearMap = W j := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (f.finrank_map_eq _).ge
    rintro _ ⟨x,hx,rfl⟩
    exact mem_of_coord hm hc (fun i hi => (he _ _).trans ((h _ _).mp hx i hi))
  refine ⟨?_,mem_of_coord hm hc⟩
  intro hx
  rw [← ht] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact fun i hi => (he _ _).trans ((h _ _).mp hy i hi)

theorem adapted_of_pure (D : MixedFiltrations K E) (hc : ∀ i, c i ∈ D.pureWeight (a i)) : AdaptedBasis c D.W a := by
  classical
  have hw (i) := D.pure_le _ (hc i)
  intro j x
  refine ⟨fun hx i hi => ?_,mem_of_coord D.inc hw⟩
  have he : (c.coord i).comp (D.cut {u | u.1 ≤ j}) = 0 := by
    apply c.ext
    intro l
    rw [LinearMap.comp_apply,LinearMap.zero_apply]
    by_cases hl : j < a l
    · rw [D.cut_zero (D.pure_outside hl (hc l)),map_zero]
    have hm := D.inc (le_of_not_gt hl) (hw l)
    rw [D.W_eq] at hm
    rw [D.cut_id hm]
    have hv : l ≠ i := by rintro rfl;exact hl hi
    simp [Basis.coord_apply,hv]
  rw [D.W_eq] at hx
  simpa only [LinearMap.comp_apply,D.cut_id hx,LinearMap.zero_apply] using DFunLike.congr_fun he x

end ZilberPink.Filtered
