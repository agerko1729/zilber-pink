import ZilberPink.ArcResolutionInput

/-!
# From a parametrization on a punctured chart to one on the closure
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {g : Vec k → Vec n}

theorem extend_torus (hg : AnalyticAt ℂ g 0) (hs : ∀ᶠ t in 𝓝[torus k] 0, g t ∈ S) :
    ∀ᶠ t in 𝓝 0, g t ∈ closure S := by
  filter_upwards [hg.eventually_analyticAt,(eventually_nhdsWithin_iff.mp hs).eventually_nhds] with t ht hi
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ ht.continuousAt
  exact ((mem_closure_iff_frequently.mp (dense_torus t)).and_eventually hi).mono
    fun _ hu => subset_closure (hu.2 hu.1)

def Reaches (S : Set (Vec n)) (F : Ultrafilter (Vec n)) : Prop :=
  ∃ (k : ℕ) (f : Vec k → Vec n), AnalyticAt ℂ f 0 ∧
    (F : Filter _) ≤ Filter.map f (𝓝[torus k] 0) ∧ ∀ᶠ t in 𝓝[torus k] 0, f t ∈ S

theorem analyticReach (h : ∀ F : Ultrafilter (Vec n), (F : Filter _) ≤ 𝓝 x → S ∈ F → Reaches S F) :
    AnalyticReach S x := by
  intro F hF hS
  obtain ⟨d,f,hf,hm,hh⟩ := h F hF hS
  exact ⟨d,f,hf,hm.trans (map_mono nhdsWithin_le_nhds),extend_torus hf hh⟩

end ArcResolution
end
end ZilberPink.Coordinates
