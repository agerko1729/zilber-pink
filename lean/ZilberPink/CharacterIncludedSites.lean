import ZilberPink.CharacterUnpointed

/-!
# Recovering the parameter germs for a marked subfamily
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : Type} [TopologicalSpace B] {U : Set ℂ} {π : B → U} (hc : Continuous π)
    {q n : ℕ} (D : Family B q) {S : B → Finset ℂ} (h : Configuration π n S)
    (hs : ∀ x, (D.X x).P ⊆ S x)

include hc h hs in
theorem Family.exists_branch_of_subset (x : B) (i : Fin q) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (π x) ∧ ∀ᶠ y in 𝓝 x, D.branch x y i = g (π y) := by
  obtain ⟨f,hf,he⟩ := h x
  let a := fun y => D.branch x y i
  let b := fun j y => f j (π y)
  have ht : ∀ᶠ y in 𝓝 x, ∃ j, b j y = a y := by
    filter_upwards [he,D.local_branch x] with y hy hD
    have hh : a y ∈ ((D.X y).P : Set ℂ) := by rw [← hD.2]; exact mem_range_self i
    have hS : a y ∈ (S y : Set ℂ) := hs y hh
    rwa [← hy.2] at hS
  obtain ⟨j,hj⟩ := ht.self_of_nhds
  have ha : ContinuousAt a x := (continuous_apply i).continuousAt.comp (D.local_branch x).self_of_nhds.1
  have hb (k) : ContinuousAt (b k) x :=
    ((hf k).continuousAt.comp continuous_subtype_val.continuousAt).comp hc.continuousAt
  have hu (k : Fin n) : ∀ᶠ y in 𝓝 x, b k y = a y → k = j := by
    by_cases e : k = j
    · exact .of_forall fun _ _ => e
    have hne : b k x ≠ a x := fun eq => e (he.self_of_nhds.1 (eq.trans hj.symm))
    filter_upwards [((hb k).sub ha).eventually_ne (sub_ne_zero.mpr hne)] with y hy hv
    exact (hy (sub_eq_zero.mpr hv)).elim
  refine ⟨f j,hf j,?_⟩
  filter_upwards [ht,eventually_all.mpr hu] with y hy he'
  obtain ⟨k,hk⟩ := hy
  rw [he' k hk] at hk
  exact hk.symm

include hc h hs in
theorem Family.branches_of_subset (hq : 0 < q) : Nonempty (D.Branches π) := by
  choose g hg he using D.exists_branch_of_subset hc h hs
  exact ⟨⟨hq,g,hg,fun x => eventually_all.mpr (he x)⟩⟩

end
end ZilberPink.Energy.Characters
