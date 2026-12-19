import ZilberPink.OWPower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm

/-!
# Polarization of tensor powers

Expand the power of a sum over each subset of the tensor slots.
Subtracting the contributions of all proper subsets isolates the
sum indexed by surjections on the slot set, hence by permutations.
-/

namespace ZilberPink.OrbitDescent

open Finset

noncomputable section

variable {α ι K E : Type*} [Fintype α] [DecidableEq α] [Field K]

private lemma sum_permutations_mem [AddCommGroup E] [Module K E]
    (U : Submodule K E) (g : (α → α) → E)
    (h : ∀ t : Finset α, ∑ f ∈ Fintype.piFinset (fun _ : α => t), g f ∈ U) :
    ∑ s : Equiv.Perm α, g s ∈ U := by
  classical
  let im := fun f : α → α => univ.image f
  let q := fun t : Finset α => ∑ f ∈ univ.filter (fun f => im f = t), g f
  have hs (t : Finset α) : ∑ w ∈ t.powerset, q w ∈ U := by
    have he : univ.filter (fun f => im f ∈ t.powerset) =
        Fintype.piFinset (fun _ : α => t) := by
      ext f
      simp [im, Finset.image_subset_iff]
    unfold q
    rw [sum_fiberwise_eq_sum_filter, he]
    exact h t
  have hq (t : Finset α) : q t ∈ U := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      have hrest : ∑ w ∈ t.powerset.erase t, q w ∈ U := by
        refine U.sum_mem fun w hw => ?_
        obtain ⟨hne, hwt⟩ := mem_erase.mp hw
        exact ih w (lt_of_le_of_ne (mem_powerset.mp hwt) hne)
      have ht := U.sub_mem (hs t) hrest
      rwa [← add_sum_erase _ _ (mem_powerset.mpr (Subset.rfl : t ⊆ t)), add_sub_cancel_right] at ht
  have he : ∑ s : Equiv.Perm α, g s = q univ := by
    refine Finset.sum_bij (fun (s : Equiv.Perm α) _ => (s : α → α)) ?_ ?_ ?_ ?_
    · intro s _
      simp [im]
    · intro s _ t _ hst
      exact Equiv.ext (congrFun hst)
    · intro f hf
      have hsur : Function.Surjective f := by
        intro i
        have hmem : i ∈ im f := by rw [(mem_filter.mp hf).2]; exact mem_univ _
        obtain ⟨j, _, hj⟩ := mem_image.mp hmem
        exact ⟨j, hj⟩
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨hsur, rfl⟩), mem_univ _, rfl⟩
    · intros; rfl
  rw [he]
  exact hq _

def tensor (u : α → Matrix ι ι K) : Matrix (α → ι) (α → ι) K :=
  fun i j => ∏ k, u k (i k) (j k)

lemma sum_tensor_mem (u : α → Matrix ι ι K) :
    ∑ s : Equiv.Perm α, tensor (u ∘ s) ∈
      Submodule.span K (Set.range (power α : Matrix ι ι K → _)) := by
  apply sum_permutations_mem _ (fun f => tensor (u ∘ f))
  intro t
  have he : ∑ f ∈ Fintype.piFinset (fun _ : α => t), tensor (u ∘ f) =
      power α (∑ j ∈ t, u j) := by
    ext i j
    simp only [Matrix.sum_apply, power, tensor, Function.comp_apply]
    exact Finset.sum_prod_piFinset t (fun k l => u l (i k) (j k))
  rw [he]
  exact Submodule.subset_span ⟨_, rfl⟩

end

end ZilberPink.OrbitDescent
