import ZilberPink.CMSweepSlice
import ZilberPink.MTPullbackRanks
import ZilberPink.UFImageDimension
import ZilberPink.ProductOrbitDrop
import ZilberPink.Graph

/-!
# Restricting an arithmetic drop to a smaller open
-/

namespace ZilberPink.Coordinates.CMSweep

open Set Function Topology
noncomputable section
variable {S B : ModelObj} {τ : S.X → B.X} (ho : IsOpenEmbedding τ) {Y : Subvariety B.X}
    (hy : ((Y : Set B.X) ∩ range τ).Nonempty)

def lift : Subvariety S.X :=
  ⟨τ ⁻¹' Y,Y.isIrreducible.preimage ho hy,Y.isClosed.preimage ho.continuous⟩

theorem lift_image (hf : S.M.RegularInCharts B.M τ) : hf.imageClosure (lift ho hy) = Y :=
  SetLike.coe_injective (closure_image_preimage_of_isPreirreducible τ ho.isOpenMap _
    (lift ho hy).isIrreducible.1 Y.isIrreducible.2 Y.isClosed)

theorem lift_dim (hf : S.M.RegularInCharts B.M τ) : sdim (lift ho hy) = sdim Y := by
  rw [← hf.sdim_imageClosure_eq_of_injOn _ ho.injective.injOn,lift_image]

theorem lift_rank (hf : S.M.RegularInCharts B.M τ) {r : ℕ} (V : Variation B.M r) :
    (V.pullback hf).data.a (lift ho hy) = V.data.a Y := by
  rw [(V.pullback_ranks hf B.smooth _).2,lift_image]

theorem lift_defect (hf : S.M.RegularInCharts B.M τ) {r : ℕ} (V : Variation B.M r) :
    (V.pullback hf).data.e (lift ho hy) = V.data.e Y := by
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,lift_rank,lift_dim ho hy hf]

theorem lift_arithmetic (hs : S.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    (he : ∀ σ x, τ (hs.act σ x) = hb.act σ (τ x))
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    Chow.DefinedOverAlgebraics S.M.chow (lift ho hy : Set S.X) := by
  refine hs.defined_of_mapsTo (lift ho hy).isClosed fun σ x hx => ?_
  change τ (hs.act σ x) ∈ (Y : Set B.X)
  rw [he]
  exact (hb.image_eq_of_definedOverAlgebraics ha σ).subset ⟨τ x,hx,rfl⟩

theorem lift_varies {T : Type} {f : B.X → T} (h : Varies f Y) (hc : ∀ a, IsClosed {x | f x = a}) :
    Varies (f ∘ τ) (lift ho hy) := by
  obtain ⟨x,hx⟩ := (lift ho hy).isIrreducible.1
  have hn : ¬ (Y : Set B.X) ⊆ {y | f y = f (τ x)} := by
    obtain ⟨u,hu,v,hv,he⟩ := h
    exact fun hh => he ((hh hu).trans (hh hv).symm)
  obtain ⟨y,hy',⟨z,rfl⟩,hz⟩ := Y.isIrreducible.2 _ _ ho.isOpen_range (hc _).isOpen_compl hy (not_subset.mp hn)
  exact ⟨z,hy',x,hx,hz⟩

theorem descend_bound {P : Subvariety B.X → Prop} {D : Set S.X} (hd : IsClosed D)
    (hn : ¬(lift ho hy : Set S.X) ⊆ D)
    (he : ∀ Z, P Z → ∀ hz : ((Z : Set B.X) ∩ range τ).Nonempty, (lift ho hz : Set S.X) ⊆ D) :
    ∃ E : Set B.X, IsClosed E ∧ ¬(Y : Set B.X) ⊆ E ∧ ∀ Z, P Z → (Z : Set B.X) ⊆ E := by
  refine ⟨(range τ)ᶜ ∪ closure (τ '' D),ho.isOpen_range.isClosed_compl.union isClosed_closure,?_,?_⟩
  · obtain ⟨y,hy',hn'⟩ := not_subset.mp hn
    intro hh
    rcases hh hy' with h | h
    · exact h (mem_range_self y)
    exact hn' ((Graph.preimage_closure_image ho.isEmbedding hd).subset h)
  intro Z hZ x hx
  by_cases hh : x ∈ range τ
  · obtain ⟨y,rfl⟩ := hh
    exact Or.inr (subset_closure ⟨y,he Z hZ ⟨τ y,hx,mem_range_self _⟩ hx,rfl⟩)
  exact Or.inl hh

end
end ZilberPink.Coordinates.CMSweep
