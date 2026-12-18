import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Compactness inside the truncation (§3.3)

The covering may have infinitely many sheets. Compactness of the
sublevel set uses only small charts with a comparison of energies to
the energy at the center on each lift.
-/

namespace ZilberPink.Energy

open Set
open scoped Topology

/-- Small lifted charts above a compact set. `chart` is a closed disk
which is a neighborhood of its center. The information in `compare`
comes from trivializing the covering on a larger disk and integrating
the log-energy Lipschitz bound along a short path. -/
theorem low_energy_compact {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B]
    (π : X → B) (e : X → ℝ) (K : Set B) (A : ℝ)
    (hp : Continuous π) (he : Continuous e) (hK : IsCompact K)
    (unique : ∀ b ∈ K, {x | π x = b ∧ e x ≤ 2 * A}.Subsingleton)
    (chart : B → Set B) (lift : X → B → X)
    (hnb : ∀ b ∈ K, chart b ∈ 𝓝 b) (hcmp : ∀ b ∈ K, IsCompact (chart b))
    (hlift : ∀ b ∈ K, ∀ y, π y = b → ContinuousOn (lift y) (chart b))
    (compare : ∀ b ∈ K, ∀ x, π x ∈ chart b →
      ∃ y, π y = b ∧ lift y (π x) = x ∧ e y ≤ 2 * e x) :
    IsCompact (π ⁻¹' K ∩ e ⁻¹' Iic A) := by
  let centers := fun b => {y | π y = b ∧ e y ≤ 2 * A}
  let pieces := fun b => ⋃ y ∈ centers b, lift y '' chart b
  have hpiece (b : B) (hb : b ∈ K) : IsCompact (pieces b) := by
    apply (unique b hb).finite.isCompact_biUnion
    intro y hy
    exact (hcmp b hb).image_of_continuousOn (hlift b hb y hy.1)
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover chart hnb
  have htotal : IsCompact (⋃ b ∈ t, pieces b) :=
    t.isCompact_biUnion (fun b hb => hpiece b (ht b hb))
  refine htotal.of_isClosed_subset ((hK.isClosed.preimage hp).inter (isClosed_Iic.preimage he)) ?_
  rintro x ⟨hx, hA⟩
  obtain ⟨b, hb, hx'⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨y, hy, hl, hn⟩ := compare b (ht b hb) x hx'
  change e x ≤ A at hA
  have hy' : y ∈ centers b := ⟨hy, by linarith⟩
  exact mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr ⟨y, hy', π x, hx', hl⟩⟩

end ZilberPink.Energy
