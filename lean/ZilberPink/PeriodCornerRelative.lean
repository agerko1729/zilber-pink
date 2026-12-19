import ZilberPink.PeriodCornerUltra

/-!
# Relative interior along a chosen approach in a subspace
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {X : Type} [TopologicalSpace X] {F : Ultrafilter X} {U : Set X} {y : X}

theorem perturb_ultra (hF : (F : Filter X) ≤ 𝓝 y) (hu : U ∈ F) :
    ∃ G : Ultrafilter X, (G : Filter X) ≤ 𝓝 y ∧ U ∈ G ∧
      ∀ K ∈ G, IsClosed K → K ∈ F ∧ ∃ z ∈ U, K ∈ 𝓝[U] z := by
  let a := (Subtype.val : U → X)
  have ha : a '' univ ∈ F := by simpa [a] using hu
  let H := Ultrafilter.ofComapInfPrincipal ha
  have he : H.map a = F := Ultrafilter.ofComapInfPrincipal_eq_of_map ha
  obtain ⟨L,ho,hc⟩ := exists_open_ultra H
  refine ⟨L.map a,?_,Ultrafilter.mem_map.mpr (Eventually.of_forall fun t => t.2),?_⟩
  · intro T ht
    obtain ⟨V,hv,hv',hy⟩ := mem_nhds_iff.mp ht
    have hm : V ∈ H.map a := he.symm ▸ hF (hv'.mem_nhds hy)
    exact mem_of_superset (Ultrafilter.mem_map.mpr (ho _ hm (hv'.preimage continuous_subtype_val))) hv
  intro K hk hK
  obtain ⟨hm,z,hz⟩ := hc (a ⁻¹' K) hk (hK.preimage continuous_subtype_val)
  refine ⟨he ▸ (show K ∈ H.map a from hm),z.1,z.2,?_⟩
  rw [← map_nhds_subtype_val z]
  exact mem_interior_iff_mem_nhds.mp hz

end ArcResolution
end
end ZilberPink.Coordinates
