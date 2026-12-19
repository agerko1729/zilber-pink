import ZilberPink.ArcResolutionInput

/-!
# Simultaneous membership decisions for local analytic sets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {F : Ultrafilter (Vec n)}

theorem Resolves.tests (h : Resolves) (hF : (F : Filter _) ≤ 𝓝 x)
    (A : Finset (Set (Vec n))) (ha : ∀ S ∈ A, ZerosAt S x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      ∀ᶠ u in 𝓝[torus k] 0, ∀ T ∈ A, (g u ∈ T ↔ T ∈ F) := by
  classical
  let I := ↥A
  choose Q hQ he using fun i : I => ha i.val i.property
  let R := Finset.univ.biUnion Q
  obtain ⟨k,g,_,hg,h₀,hm,hh⟩ := h hF R (by
    intro f hf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
    exact hQ i f hi)
  have hu : Tendsto g (𝓝[torus k] 0) (𝓝 x) := h₀ ▸ hg.continuousAt.mono_left nhdsWithin_le_nhds
  have hd (i : I) : (∀ᶠ u in 𝓝[torus k] 0, g u ∈ i.val) ∨
      (∀ᶠ u in 𝓝[torus k] 0, g u ∉ i.val) := by
    by_cases hx : ∀ f ∈ Q i, ∀ᶠ u in 𝓝 0, f (g u) = 0
    · left
      have h' := eventually_all.mpr (fun f : ↥(Q i) => hx f.val f.2)
      filter_upwards [hu.eventually (he i),h'.filter_mono nhdsWithin_le_nhds] with v hv hq
      exact hv.mpr fun f hf => hq ⟨f,hf⟩
    right
    push Not at hx
    obtain ⟨f,hf,hv⟩ := hx
    have hn := (hh f (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf⟩)).resolve_left (not_eventually.mpr hv)
    filter_upwards [hu.eventually (he i),eventually_nhdsWithin_iff.mpr hn] with z hz ht h'
    exact ht (hz.mp h' f hf)
  have heq (i : I) : ∀ᶠ u in 𝓝[torus k] 0, g u ∈ i.val ↔ i.val ∈ F := by
    rcases hd i with hi|hi
    · exact hi.mono fun _ hv => iff_of_true hv (hm hi)
    have he' : (i.val)ᶜ ∈ (F : Filter _) := hm hi
    have hn : i.val ∉ F := fun ht => (Filter.nonempty_of_mem (inter_mem ht he')).elim fun _ hy => hy.2 hy.1
    exact hi.mono fun _ hv => iff_of_false hv hn
  exact ⟨k,g,hg,h₀,hm,(eventually_all.mpr heq).mono fun _ hz T hT => hz ⟨T,hT⟩⟩

end ArcResolution
end
end ZilberPink.Coordinates
