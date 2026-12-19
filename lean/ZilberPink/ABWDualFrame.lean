import ZilberPink.ABWFrame

/-!
# Equations in the complementary integral coordinates

The rows indexed by the complement are a dyadic
integral basis of the annihilator.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

namespace Frame

variable (F : Frame q)

theorem independent : LinearIndependent R F.eval := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := DFunLike.congr_fun hc (column (F.vec i))
  simpa [LinearMap.sum_apply,LinearMap.smul_apply,eval_vec,mul_ite] using he

theorem dual_expand (v : Dual R (Space q)) : ∑ i, v (column (F.vec i)) • F.eval i = v := by
  apply LinearMap.ext
  intro x
  have he := congrArg v (F.expand x)
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,mul_comm] using he

def complement (J : Finset (Fin q)) : {i : Fin q // i ∉ J} → Dual R (Space q) :=
  fun i => F.eval i

theorem complement_independent (J : Finset (Fin q)) : LinearIndependent R (F.complement J) :=
  F.independent.comp Subtype.val Subtype.val_injective

theorem complement_span (J : Finset (Fin q)) :
    Submodule.span R (Set.range (F.complement J)) = (F.space J).dualAnnihilator := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx => F.mem_space.mp hx _ i.prop
  intro v hv
  rw [← F.dual_expand v]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ J
  · have he : v (column (F.vec i)) = 0 := (Submodule.mem_dualAnnihilator v).mp hv _ (F.vec_mem hi)
    rw [he,zero_smul]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
