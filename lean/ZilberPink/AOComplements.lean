import ZilberPink.MNRepresentation
import Mathlib.LinearAlgebra.Projection

/-!
# Finitely many complements suffice

In a finitely generated semisimple module, complements
to all submodules can be chosen from one finite list.
Two submodules with the same complement are isomorphic.
-/

namespace ZilberPink.Arithmetic

open Set

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [Module.Finite R M]

theorem exists_finite_complements :
    ∃ T : Set (Submodule R M), T.Finite ∧ ∀ U : Submodule R M, ∃ V ∈ T, IsCompl V U := by
  obtain ⟨s, hs, he, ha⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  let T := sSup '' powerset s
  have hf : T.Finite := (WellFoundedGT.finite_of_sSupIndep hs).powerset.image _
  refine ⟨T, hf, fun U => ?_⟩
  have h₀ : {V ∈ T | Disjoint U V}.Nonempty := ⟨⊥, ⟨∅, empty_subset _, sSup_empty⟩, disjoint_bot_right⟩
  obtain ⟨V, ⟨hv, hd⟩, hmax⟩ := wellFounded_gt.has_min _ h₀
  refine ⟨V, hv, (show IsCompl U V from ⟨hd, codisjoint_iff.mpr (top_unique ?_)⟩).symm⟩
  rw [← he]
  refine sSup_le fun a h => ?_
  by_contra hn
  have hat := isSimpleModule_iff_isAtom.mp (ha a h)
  have hdis : Disjoint a (U ⊔ V) :=
    disjoint_iff.mpr ((hat.le_iff.mp inf_le_left).resolve_right (fun hh => hn (inf_eq_left.mp hh)))
  have hlt : V < V ⊔ a := lt_of_le_of_ne le_sup_left (fun hh => hn ((hh.symm ▸ le_sup_right).trans le_sup_right))
  refine hmax _ ⟨?_, hd.disjoint_sup_right_of_disjoint_sup_left hdis.symm⟩ hlt
  obtain ⟨t, ht, rfl⟩ := hv
  exact ⟨insert a t, insert_subset h ht, sSup_insert.trans (sup_comm _ _)⟩

theorem exists_finite_module_types :
    ∃ T : Set (Submodule R M), T.Finite ∧ ∀ U : Submodule R M, ∃ V ∈ T, Nonempty (U ≃ₗ[R] V) := by
  obtain ⟨T, hf, h⟩ := exists_finite_complements R M
  choose g hg using fun V : Submodule R M => exists_isCompl V
  refine ⟨g '' T, hf.image _, fun U => ?_⟩
  obtain ⟨V, hv, hc⟩ := h U
  exact ⟨g V, ⟨V, hv, rfl⟩, ⟨(V.quotientEquivOfIsCompl U hc).symm.trans
    (V.quotientEquivOfIsCompl (g V) (hg V))⟩⟩

end ZilberPink.Arithmetic
