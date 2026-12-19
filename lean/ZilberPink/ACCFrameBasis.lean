import ZilberPink.ABWFrame

/-!
# Integral vectors giving a quotient basis

The coordinate vectors outside an adapted kernel
form a basis after passing to any surjective quotient.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

namespace Frame

variable (F : Frame q) (J : Finset (Fin q)) {E : Type} [AddCommGroup E] [Module R E]
    (L : Space q →ₗ[R] E)

def projected (i : {j : Fin q // j ∉ J}) : E := L (column (F.vec i))

theorem projected_independent (h : L.ker ≤ F.space J) : LinearIndependent R (F.projected J L) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let v := ∑ j : {j : Fin q // j ∉ J}, c j • column (F.vec j)
  have hv : v ∈ L.ker := by
    rw [LinearMap.mem_ker]
    simpa only [v,map_sum,map_smul,projected] using hc
  have he := F.mem_space.mp (h hv) _ i.prop
  simpa [v,eval_vec,mul_ite,Subtype.coe_inj] using he

theorem projected_span (h : F.space J ≤ L.ker) (hs : Function.Surjective L) :
    Submodule.span R (Set.range (F.projected J L)) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨x,rfl⟩ := hs y
  rw [← F.expand x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  by_cases hi : i ∈ J
  · rw [show L (column (F.vec i)) = 0 from h (F.vec_mem hi),smul_zero]
    exact Submodule.zero_mem _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

def quotientBasis (h : F.space J = L.ker) (hs : Function.Surjective L) : Basis {j : Fin q // j ∉ J} R E :=
  Basis.mk (F.projected_independent J L h.ge) (F.projected_span J L h.le hs).ge

theorem quotientBasis_apply (h : F.space J = L.ker) (hs : Function.Surjective L) (i) :
    F.quotientBasis J L h hs i = L (column (F.vec i)) := Basis.mk_apply _ _ _

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
