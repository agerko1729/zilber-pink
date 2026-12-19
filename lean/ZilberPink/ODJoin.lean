import ZilberPink.ODWord

/-!
# A tuple of tensor lines as one tensor line

The tuple may have different tensor degrees and copy
indices. Tensor factors are indexed by their disjoint union.
-/

namespace ZilberPink.OrbitDescent

variable {J ι : Type} {α β : J → Type} [Fintype J]

noncomputable def joined (x : ∀ j, Copies ι (α j) (β j)) : Copies ι (Sigma α) (∀ j, β j) :=
  fun b i => ∏ j, x j (b j) (fun k => i ⟨j, k⟩)

theorem joined_map (x : ∀ j, Copies ι (α j) (β j)) (σ : ℂ ≃+* ℂ) :
    joined (fun j b i => σ (x j b i)) = fun b i => σ (joined x b i) := by
  ext b i
  exact (map_prod σ _ _).symm

variable [DecidableEq J] [Fintype ι] [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]

theorem joined_act (x : ∀ j, Copies ι (α j) (β j)) (A : Matrix ι ι ℂ) :
    joined (fun j => act A (x j)) = act A (joined x) := by
  ext b i
  change (∏ j, ∑ v : α j → ι, (∏ k, A (i ⟨j, k⟩) (v k)) * x j (b j) v) =
    ∑ v : Sigma α → ι, (∏ k, A (i k) (v k)) * ∏ j, x j (b j) (fun k => v ⟨j, k⟩)
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (Equiv.piCurry (fun (j : J) (_ : α j) => ι)) _ _ fun v => ?_
  rw [Fintype.prod_sigma, Finset.prod_mul_distrib]
  rfl

end ZilberPink.OrbitDescent
