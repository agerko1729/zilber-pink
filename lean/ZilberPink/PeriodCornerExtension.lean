import ZilberPink.PeriodCornerConnected

/-!
# The maximal domain with finite limiting values in a box
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {Y : Type} [TopologicalSpace Y] [Nonempty Y] [T2Space Y]
    {I : Set (Fin n)} {q : Vec n → Y} {v : Vec n} {b : Y}

def limit (I : Set (Fin n)) (q : Vec n → Y) (t : Vec n) := limUnder (𝓝[box I] t) q

def extended (I : Set (Fin n)) (q : Vec n → Y) :=
  {t ∈ Metric.ball 0 1 | Tendsto q (𝓝[box I] t) (𝓝 (limit I q t))}

def ClusterTest (I : Set (Fin n)) (q : Vec n → Y) :=
  ∀ t ∈ Metric.ball 0 1, ∀ b, MapClusterPt b (𝓝[box I] t) q → Tendsto q (𝓝[box I] t) (𝓝 b)

theorem limit_eq (hv : v ∈ Metric.ball 0 1) (h : Tendsto q (𝓝[box I] v) (𝓝 b)) :
    v ∈ extended I q ∧ limit I q v = b := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono (region_subset_box I) (ball_sub_region hv))
  have he : limit I q v = b := h.limUnder_eq
  exact ⟨⟨hv,he.symm ▸ h⟩,he⟩

theorem limit_eq_on (hc : ∀ t ∈ box I, ContinuousAt q t) : EqOn (limit I q) q (box I) :=
  fun _ h => (limit_eq h.1 ((hc _ h).tendsto.mono_left nhdsWithin_le_nhds)).2

omit [T2Space Y] in
theorem limit_mem_closure (hv : v ∈ extended I q) : limit I q v ∈ closure (q '' box I) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono (region_subset_box I) (ball_sub_region hv.1))
  exact isClosed_closure.mem_of_tendsto hv.2 (eventually_mem_nhdsWithin.mono fun _ h => subset_closure (mem_image_of_mem _ h))

end ArcResolution
end
end ZilberPink.Coordinates
