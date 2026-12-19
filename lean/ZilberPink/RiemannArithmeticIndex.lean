import ZilberPink.AAICompletion

namespace ZilberPink.Trace

open Function Set Filter ProfiniteGrp
open scoped Topology
noncomputable section

variable {N E : Type} [Group N] [Group E] (i : N →* E)

private def test (U : FiniteIndexNormalSubgroup E) :=
  ((limitCone (ProfiniteCompletion.diagram (GrpCat.of E))).π.app U).hom

private theorem test_one (U : FiniteIndexNormalSubgroup E) (y : E) :
    test U (eta E y) = 1 ↔ y ∈ U.toSubgroup := QuotientGroup.eq_one_iff y

private theorem eventually_test (U : FiniteIndexNormalSubgroup E) (x : Completion E) :
    ∀ᶠ y in 𝓝 x, test U y = test U x := by
  let d := ProfiniteCompletion.diagram (GrpCat.of E)
  haveI : Finite (d.obj U) := inferInstanceAs (Finite (E ⧸ U.toSubgroup))
  exact (test U).continuous_toFun.continuousAt.eventually ((isOpen_discrete {test U x}).eventually_mem rfl)

theorem completedMap_injective_of_finiteIndex (hi : Injective i) (hf : i.range.FiniteIndex) :
    Injective (completedMap i) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
  apply Subtype.ext
  funext U
  let H := U.toSubgroup.map i
  haveI : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,show H.index = _ from U.toSubgroup.index_map_of_injective hi]
    exact mul_ne_zero U.toSubgroup.index_ne_zero_of_finite hf.index_ne_zero
  let V := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
  have hv := (completedMap_continuous i).continuousAt.eventually
    (eventually_test V (completedMap i x))
  obtain ⟨_,⟨hu,ht⟩,⟨y,rfl⟩⟩ :=
    mem_closure_iff_nhds.mp (dense_eta N x) _ ((eventually_test U x).and hv)
  change test V (completedMap i (eta N y)) = test V (completedMap i x) at ht
  rw [hx,completedMap_eta] at ht
  obtain ⟨z,hz,he⟩ := H.normalCore_le ((test_one V _).mp ht)
  change test U x = 1
  exact hu.symm.trans ((test_one U y).mpr (hi he ▸ hz))

theorem isOpen_completedMap_range (hf : i.range.FiniteIndex) :
    IsOpen ((completedMap i).range : Set (Completion E)) := by
  letI := hf
  let V := FiniteIndexNormalSubgroup.ofSubgroup i.range.normalCore
  apply Subgroup.isOpen_of_mem_nhds
  filter_upwards [eventually_test V 1] with x hx
  change x ∈ range (completedMap i)
  rw [← (isCompact_range (completedMap_continuous i)).isClosed.closure_eq]
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  obtain ⟨_,⟨hy,ht⟩,⟨y,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta E x) _ (inter_mem hW (eventually_test V x))
  obtain ⟨a,rfl⟩ := i.range.normalCore_le ((test_one V _).mp (ht.trans (hx.trans (map_one _))))
  exact ⟨_,hy,eta N a,completedMap_eta i a⟩

end
end ZilberPink.Trace
