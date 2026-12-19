import ZilberPink.OWRelations
import ZilberPink.OWAverage

/-!
# Relations among permuted tensors

An implication between all linear relations on the permuted
lists yields one interpolating operator. Averaging that operator
gives simultaneous interpolation in the span of tensor powers.
-/

namespace ZilberPink.OrbitDescent

noncomputable section

variable {α ι β K : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Field K]

private def applyList (u : β → (α → ι) → K) :
    Matrix (α → ι) (α → ι) K →ₗ[K] (β → (α → ι) → K) where
  toFun A j := A.mulVec (u j)
  map_add' A B := funext fun j => Matrix.add_mulVec A B (u j)
  map_smul' c A := funext fun j => Matrix.smul_mulVec c A (u j)

variable [Fintype β] [CharZero K]

theorem mem_span_power_of_relations (u v : β → (α → ι) → K)
    (h : ∀ c : β × Equiv.Perm α → K,
      ∑ j, c j • perm j.2 (u j.1) = 0 → ∑ j, c j • perm j.2 (v j.1) = 0) :
    v ∈ Submodule.span K (Set.range fun A : Matrix ι ι K => fun j => (power α A).mulVec (u j)) := by
  classical
  obtain ⟨T, hT⟩ := exists_linear_of_relations (fun j : β × Equiv.Perm α => perm j.2 (u j.1))
    (fun j => perm j.2 (v j.1)) h
  let A := LinearMap.toMatrix' T
  let U := Submodule.span K (Set.range fun A : Matrix ι ι K => fun j => (power α A).mulVec (u j))
  have hs (s : Equiv.Perm α) : applyList u (relabel s A) = v := by
    funext j
    change (relabel s A).mulVec (u j) = v j
    have he : A.mulVec (perm s (u j)) = perm s (v j) :=
      (LinearMap.toMatrix'_mulVec T _).trans (hT (j,s))
    rw [relabel_mulVec, he, perm_inv]
  have hu : Submodule.span K (Set.range (power α : Matrix ι ι K → _)) ≤ U.comap (applyList u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact Submodule.subset_span ⟨B, rfl⟩
  have hh : applyList u (∑ s : Equiv.Perm α, relabel s A) ∈ U := hu (sum_relabel_mem A)
  simp only [map_sum, hs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K] at hh
  have hn : (Fintype.card (Equiv.Perm α) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := U.smul_mem (Fintype.card (Equiv.Perm α) : K)⁻¹ hh
  rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at this

end

end ZilberPink.OrbitDescent
