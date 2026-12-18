import ZilberPink.RadialPath

/-!
# Extending a continuous lift to a specified central point

The path on the punctured interval stays on one side of a
separation. Upper semicontinuity then forces convergence to
the unique point of the central fiber on that side.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)]

theorem extend_lift {h : ℝ → Vec d} {u : ℝ → Vec n} {t : Vec d} {x : Vec n} {U V : Set (Vec n)}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hc : ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t → g ∘ coords P = x ∨ g ∘ coords P ∈ V)
    (hh : Continuous h) (ht : h 0 = t) (hf : ContinuousOn u (Ioc 0 1)) (hone : u 1 ∈ U)
    (huv : ∀ s ∈ Ioc (0 : ℝ) 1, u s ∈ U ∪ V)
    (hl : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ g : Coord P →ₐ[ℂ] ℂ, Above g (h s) ∧ u s = g ∘ coords P) :
    ∃ w : ℝ → Vec n, ContinuousOn w (Icc 0 1) ∧ w 0 = x ∧ ∀ s ∈ Ioc (0 : ℝ) 1, w s = u s ∧ w s ∈ U := by
  have hs : u '' Ioc (0 : ℝ) 1 ⊆ U :=
    IsPreconnected.subset_left_of_subset_union hu hv hd (image_subset_iff.mpr huv)
      ⟨u 1, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩, hone⟩ (isPreconnected_Ioc.image _ hf)
  have hlim : Tendsto u (𝓝[Ioc 0 1] 0) (𝓝 x) := by
    intro W hw
    have hsub : ∀ g : Coord P →ₐ[ℂ] ℂ, Above g t → g ∘ coords P ∈ interior W ∪ V := by
      intro g hg
      rcases hc g hg with he | he
      · exact Or.inl (he.symm ▸ mem_interior_iff_mem_nhds.mpr hw)
      · exact Or.inr he
    have hnear := upper_lift P (isOpen_interior.union hv) hsub
    rw [← ht] at hnear
    change ∀ᶠ s in 𝓝[Ioc 0 1] 0, u s ∈ W
    filter_upwards [((hh.tendsto 0).eventually hnear).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs' hs''
    obtain ⟨g, hg, he⟩ := hl s hs''
    have hm : u s ∈ interior W ∪ V := he.symm ▸ hs' g hg
    exact interior_subset (hm.resolve_right (disjoint_left.mp hd (hs ⟨s, hs'', rfl⟩)))
  have he : Icc (0 : ℝ) 1 \ {0} = Ioc 0 1 := by
    ext s
    simp [lt_iff_le_and_ne, ne_comm, and_assoc, and_comm]
  refine ⟨Function.update u 0 x, ?_, Function.update_self _ _ _, ?_⟩
  · rw [continuousOn_update_iff, he]
    exact ⟨hf, fun _ => hlim⟩
  intro s h
  rw [Function.update_of_ne h.1.ne']
  exact ⟨rfl, hs ⟨s, h, rfl⟩⟩

end ZilberPink.PrimeChart
