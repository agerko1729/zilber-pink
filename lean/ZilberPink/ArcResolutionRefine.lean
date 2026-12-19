import ZilberPink.ArcResolutionTest
import ZilberPink.ArcResolutionFill

/-!
# Pulling analytic conditions through a chart and resolving them a second time
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {g : Vec k → Vec n} {F : Ultrafilter (Vec n)}

theorem Resolves.reaches_chart (h : Resolves) (hg : AnalyticAt ℂ g 0)
    (hF : (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0)) (hs : S ∈ F)
    {T : Set (Vec k)} (hz : ZerosAt T 0)
    (ht : ∀ᶠ u in 𝓝[torus k] 0, g u ∈ S ↔ u ∈ T) : Reaches S F := by
  classical
  obtain ⟨L,hl,he⟩ := Resolution.lift_ultra hF
  have hs' : ∀ᶠ u in (L : Filter _), g u ∈ S := by
    change S ∈ Filter.map g (L : Filter _)
    rwa [he]
  have hT : T ∈ L := ((ht.filter_mono hl).and hs').mono fun _ h => h.1.mp h.2
  have hN : (torus k)ᶜ ∉ L := by
    intro hn
    obtain ⟨_,ha,hb⟩ := Filter.nonempty_of_mem (inter_mem hn (hl self_mem_nhdsWithin))
    exact ha hb
  obtain ⟨d,v,hv,h₀,hm,ha⟩ := h.tests (hl.trans nhdsWithin_le_nhds) {T,(torus k)ᶜ} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact hz
    exact zeros_torus _)
  have htor : ∀ᶠ u in 𝓝[torus d] 0, v u ∈ torus k :=
    ha.mono fun _ hh => not_not.mp fun hn => hN ((hh (torus k)ᶜ (by simp)).mp hn)
  have hv' : Tendsto v (𝓝[torus d] 0) (𝓝[torus k] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h₀] using hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,htor⟩
  refine ⟨d,g ∘ v,hg.comp_of_eq hv h₀,?_,?_⟩
  · rw [← he,← Filter.map_map]; exact map_mono hm
  filter_upwards [hv'.eventually ht,ha] with u hu h'
  exact hu.mpr ((h' T (by simp)).mpr hT)

end ArcResolution
end
end ZilberPink.Coordinates
