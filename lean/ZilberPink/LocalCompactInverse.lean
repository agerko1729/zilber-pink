import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Continuity of an inverse near a compact subset germ

If a continuous local injection from a subset has a right
inverse continuous at the center, compact neighborhoods in
the subset give continuity of that inverse near the center.
-/

namespace ZilberPink

open Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

def CompactGerm (A : Set X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ K ⊆ U ∩ A, IsCompact K ∧ K ∈ 𝓝[A] x

theorem CompactGerm.continuous_inverse {A : Set X} {x : X} {t : Y}
    {f : X → Y} {g : Y → X} (hc : CompactGerm A x) (hg : Tendsto g (𝓝 t) (𝓝 x))
    (hl : ∀ᶠ y in 𝓝 x, y ∈ A → ContinuousWithinAt f A y ∧ g (f y) = y)
    (hr : ∀ᶠ u in 𝓝 t, g u ∈ A ∧ f (g u) = u) :
    ∀ᶠ u in 𝓝 t, ContinuousAt g u := by
  obtain ⟨K, hK, hk, hx⟩ := hc _ hl
  have hf : ContinuousOn f K := fun y hy =>
    ((hK hy).1 (hK hy).2).1.mono fun _ hm => (hK hm).2
  have ht : Tendsto g (𝓝 t) (𝓝[A] x) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg
    (hr.mono fun _ h => h.1)
  have he : ∀ᶠ u in 𝓝 t, g u ∈ K ∧ f (g u) = u := (ht.eventually hx).and (hr.mono fun _ h => h.2)
  filter_upwards [he.eventually_nhds] with u hu
  intro W hW
  obtain ⟨U, hs, ho, hm⟩ := mem_nhds_iff.mp hW
  have hj : IsClosed (f '' (K \ U)) :=
    ((hk.diff ho).image_of_continuousOn (hf.mono diff_subset)).isClosed
  have hn : u ∉ f '' (K \ U) := by
    rintro ⟨y, ⟨hy, hn⟩, heq⟩
    rw [← heq, ((hK hy).1 (hK hy).2).2] at hm
    exact hn hm
  change ∀ᶠ v in 𝓝 u, g v ∈ W
  filter_upwards [hu, hj.isOpen_compl.mem_nhds hn] with v hv hn
  apply hs
  by_contra! hm
  exact hn ⟨g v, ⟨hv.1, hm⟩, hv.2⟩

end ZilberPink
