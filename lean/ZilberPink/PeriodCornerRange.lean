import ZilberPink.PeriodCornerValues

/-!
# Recovering the closure of all attained periods from finitely many charts
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms


namespace TorusChart
variable (J : Finset M.TorusChart) {Y : Type} [TopologicalSpace Y] [Nonempty Y] [T2Space Y] (p : X → Y)


theorem values_eq (hc : ∀ P ∈ J, ∀ t ∈ box univ, ContinuousAt (p ∘ P.f) t)
    (h : ∀ P ∈ J, ClusterTest univ (p ∘ P.f)) (hs : ∀ x, ∃ P ∈ J, x ∈ P.seen) :
    values J p = closure (range p) := by
  refine Subset.antisymm ?_ (closure_minimal ?_ (closed_values J p h))
  · intro y hy
    obtain ⟨P,_,u,ht,rfl⟩ := mem_iUnion₂.mp hy
    have hq : (p ∘ P.f) '' box univ ⊆ range p := image_subset_iff.mpr (fun _ _ => mem_range_self _)
    exact closure_mono hq (limit_mem_closure ht.2)
  rintro _ ⟨t,rfl⟩
  obtain ⟨P,hp,u,⟨hu,hb⟩,rfl⟩ := hs t
  obtain ⟨ht,he⟩ := limit_eq hb.1 ((hc P hp u hb).tendsto.mono_left nhdsWithin_le_nhds)
  exact mem_iUnion₂.mpr ⟨P,hp,u,⟨hu,ht⟩,he⟩

end TorusChart

end ProjectiveModel
end
end ZilberPink.Coordinates
