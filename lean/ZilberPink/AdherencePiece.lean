import ZilberPink.AdherenceShift

/-!
# Finding a patch contained in one member of a countable cover
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace AttachedChart

variable {d : ℕ} {S U : Set (Vec d)} {x : Vec d} (L : AttachedChart S x U)

theorem exists_piece {I : Type} [Countable I] (C : I → Set (Vec d)) (hc : ∀ i, IsClosed (C i))
    (hS : ∀ᶠ t in 𝓝 0, ∃ i, L.g t ∈ C i) :
    ∃ (R : AttachedChart S x U) (i : I), ∀ᶠ y in 𝓝 (R.g 0), y ∈ S → y ∈ C i := by
  have hq := L.analytic.continuousAt.eventually (L.inverse.eventually_analyticAt.and L.covers.eventually_nhds)
  obtain ⟨W,hW,ho,h0⟩ := mem_nhds_iff.mp
    ((L.analytic.eventually_analyticAt.and hS).and (L.nearby.and (L.lands.and hq)))
  letI : Nonempty W := ⟨⟨0,h0⟩⟩
  letI : BaireSpace W := ho.baireSpace
  let f : W → Vec d := fun t => L.g t.val
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    ((hW t.property).1.1.continuousAt.comp_of_eq continuous_subtype_val.continuousAt rfl)
  have he : (⋃ i, f ⁻¹' C i) = univ := eq_univ_of_forall (fun t => mem_iUnion.mpr (hW t.property).1.2)
  obtain ⟨i,t,ht⟩ := nonempty_interior_of_iUnion_of_closed (fun i => (hc i).preimage hf) he
  have hs : L.g ⁻¹' C i ∈ 𝓝 t.val := by
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq t]
    exact mem_interior_iff_mem_nhds.mp ht
  obtain ⟨⟨R,hR⟩,⟨_,he⟩,hq,hr⟩ := (hW t.property).2
  refine ⟨R,i,?_⟩
  rw [hR]
  have hu : Tendsto L.q (𝓝 (L.g t.val)) (𝓝 t.val) := by simpa only [he] using hq.continuousAt.tendsto
  filter_upwards [hu.eventually hs,hr] with y hy hy' hS
  exact (hy' hS) ▸ hy

end AttachedChart
end
end ZilberPink.ComplexGerms
